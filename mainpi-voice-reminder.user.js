// ==UserScript==
// @name         Mainpi 看診進度語音報號助手
// @namespace    https://github.com/dxgrey/No_Reminder
// @version      1.1.0
// @description  在 mainpi.com 看診進度頁選擇監控診間、設定每號提醒或靠近再報與自己的號碼（預設 6 號前提醒報到），號碼變動時自動中文語音報號，並動態預測看診時間（含歷史學習與每兩號插一過號規則）
// @author       dxgrey
// @match        https://www.mainpi.com/query*
// @downloadURL  https://raw.githubusercontent.com/dxgrey/No_Reminder/main/mainpi-voice-reminder.user.js
// @updateURL    https://raw.githubusercontent.com/dxgrey/No_Reminder/main/mainpi-voice-reminder.user.js
// @grant        GM_getValue
// @grant        GM_setValue
// @grant        GM_addStyle
// @run-at       document-idle
// ==/UserScript==

(function () {
  'use strict';

  const PAGE_KEY = `${location.pathname}${location.search}`;
  const STORAGE_KEY = `mpvr_cfg_${PAGE_KEY}`;
  const STATS_STORAGE_KEY = `mpvr_stats_${PAGE_KEY}`;
  const POLL_INTERVAL_MS = 2000;
  const MAX_LOGS = 8;

  // 時間預測合理樣本過濾（排除小於 3 秒的異常連跳與大於 45 分鐘的休診間隔）
  const MIN_VALID_STEP_SEC = 3;
  const MAX_VALID_STEP_SEC = 2700;
  const MAX_VALID_JUMP = 10;
  // 過號插入判斷門檻：單號耗時 >= 基準單人時間的 1.65 倍，視為可能插入 1 位過號
  const LATE_INSERT_RATIO_MIN = 1.65;
  const LATE_INSERT_RATIO_MAX = 3.5;
  const DEFAULT_LATE_SLOT_PROB = 0.35; // 初始「每兩號插一過號」實際有過號回診的先驗機率

  const DEFAULT_CONFIG = {
    mode: 'all', // 'all' (每號都語音提醒) | 'near' (靠近再報)
    leadCount: 6, // 預設提前 6 號提醒該去診所報到
    rate: 1.0,
    volume: 1.0,
    repeat: 1,
    collapsed: false,
    rooms: {} // { [roomId]: { selected: boolean, myNumber: string } }
  };

  // Runtime state
  let config = loadJson(STORAGE_KEY, DEFAULT_CONFIG);
  config.rooms = { ...(config.rooms || {}) };

  // 歷史統計（跨次開啟網頁持久化保存）
  // { [roomId]: { normalSec, effectiveSecPerNum, lateInsertProb, totalSamples, recentBaseSamples: number[], updatedAt } }
  let historyStats = loadJson(STATS_STORAGE_KEY, {});

  // 本次偵測統計（從開啟網頁 / 開始偵測後即時累積）
  // { [roomId]: { lastNum, lastChangeTs, samples: number[], normalSamples: number[], lateChecks: number, lateHits: number, ewmaNormalSec, ewmaEffectiveSec, sessionLateProb } }
  let sessionStats = {};

  let monitoringActive = false; // 每次載入頁面需由使用者點一次按鈕以解鎖 Chrome 語音自動播放
  let discoveredRooms = []; // [{ id, label, speechName, el, lastRaw, lastNum }]
  let observers = [];
  let pollTimer = null;
  let logs = [];
  let cachedVoices = [];

  // ---------- Storage Helpers ----------
  function structuredCloneSafe(obj) {
    return JSON.parse(JSON.stringify(obj));
  }

  function loadJson(key, fallback) {
    try {
      let raw = null;
      if (typeof GM_getValue === 'function') {
        raw = GM_getValue(key, null);
      } else {
        raw = localStorage.getItem(key);
      }
      if (!raw) return structuredCloneSafe(fallback);
      const parsed = typeof raw === 'string' ? JSON.parse(raw) : raw;
      if (fallback && typeof fallback === 'object' && !Array.isArray(fallback)) {
        return { ...structuredCloneSafe(fallback), ...parsed };
      }
      return parsed;
    } catch (err) {
      console.warn(`[MPVR] 讀取 ${key} 失敗，使用預設值:`, err);
      return structuredCloneSafe(fallback);
    }
  }

  function saveJson(key, value) {
    try {
      const serialized = JSON.stringify(value);
      if (typeof GM_setValue === 'function') {
        GM_setValue(key, serialized);
      } else {
        localStorage.setItem(key, serialized);
      }
    } catch (err) {
      console.warn(`[MPVR] 儲存 ${key} 失敗:`, err);
    }
  }

  function saveConfig() {
    saveJson(STORAGE_KEY, config);
  }

  function saveHistoryStats() {
    saveJson(STATS_STORAGE_KEY, historyStats);
  }

  // ---------- Dynamic ETA Prediction Engine ----------
  function ensureRoomSessionStats(roomId, currentNum, nowMs) {
    if (!sessionStats[roomId]) {
      sessionStats[roomId] = {
        lastNum: currentNum,
        lastChangeTs: currentNum !== null ? nowMs : null,
        samples: [], // 每次跳號換算的「每號耗時（秒）」
        normalSamples: [], // 推估為「純正常號（無插過號）」的單人耗時
        lateChecks: 0, // 單號步進觀察次數
        lateHits: 0, // 偵測到疑似插過號的次數
        ewmaNormalSec: null,
        ewmaEffectiveSec: null,
        sessionLateProb: null
      };
    }
    return sessionStats[roomId];
  }

  function computeLowerMedian(arr) {
    if (!arr || !arr.length) return null;
    const sorted = [...arr].sort((a, b) => a - b);
    // 取較快的那 60% 之中位數，減少過號雙倍間隔對單人基準時間的拉抬
    const cutoff = Math.max(1, Math.ceil(sorted.length * 0.6));
    const sub = sorted.slice(0, cutoff);
    const mid = Math.floor(sub.length / 2);
    return sub.length % 2 === 1 ? sub[mid] : (sub[mid - 1] + sub[mid]) / 2;
  }

  function recordTimingObservation(roomId, oldNum, newNum, nowMs) {
    const sess = ensureRoomSessionStats(roomId, oldNum, nowMs);

    // 若之前沒有基準時間或號碼不是正向遞增，僅重設基準點
    if (
      oldNum === null ||
      newNum === null ||
      sess.lastChangeTs === null ||
      newNum <= oldNum
    ) {
      sess.lastNum = newNum;
      sess.lastChangeTs = nowMs;
      return;
    }

    const deltaNum = newNum - oldNum;
    const deltaSec = (nowMs - sess.lastChangeTs) / 1000;

    // 更新基準點
    sess.lastNum = newNum;
    sess.lastChangeTs = nowMs;

    // 過濾異常資料（過短連跳、休診大間隔或一次跳太多號）
    if (
      deltaNum <= 0 ||
      deltaNum > MAX_VALID_JUMP ||
      deltaSec < MIN_VALID_STEP_SEC ||
      deltaSec > MAX_VALID_STEP_SEC
    ) {
      return;
    }

    const secPerNum = deltaSec / deltaNum;
    const hist = historyStats[roomId] || {
      normalSec: null,
      effectiveSecPerNum: null,
      lateInsertProb: DEFAULT_LATE_SLOT_PROB,
      totalSamples: 0,
      recentBaseSamples: [],
      updatedAt: null
    };

    // 1. 取得目前用來判斷「是否插入過號」的單人基準時間參考值
    const refPool = [...(hist.recentBaseSamples || []), ...sess.normalSamples];
    const baseRef =
      sess.ewmaNormalSec ||
      computeLowerMedian(refPool) ||
      hist.normalSec ||
      secPerNum;

    // 2. 判斷本次跳號是否疑似包含過號插入（僅在單號跳動時判斷最準確）
    let inferredNormalSec = secPerNum;
    let isLikelyLateInsert = false;

    if (deltaNum === 1 && baseRef > 0 && (sess.samples.length >= 1 || hist.totalSamples >= 1)) {
      const ratio = deltaSec / baseRef;
      sess.lateChecks += 1;
      if (ratio >= LATE_INSERT_RATIO_MIN && ratio <= LATE_INSERT_RATIO_MAX) {
        isLikelyLateInsert = true;
        sess.lateHits += 1;
        // 該步耗時包含 1 位正常號 + 1 位過號，推估單人時間約為一半
        inferredNormalSec = deltaSec / 2;
      }

      // 每兩號才會有 1 個過號插槽，因此「單號遇到插過號的頻率 × 2」即為每個過號插槽實際被使用的機率
      const rawSlotProb = clamp((sess.lateHits / sess.lateChecks) * 2, 0.05, 1.0);
      const alphaProb = 0.35;
      sess.sessionLateProb =
        sess.sessionLateProb === null
          ? rawSlotProb
          : alphaProb * rawSlotProb + (1 - alphaProb) * sess.sessionLateProb;

      // 同步平滑更新歷史過號機率
      const histProbAlpha = hist.totalSamples < 10 ? 0.25 : 0.12;
      hist.lateInsertProb = clamp(
        histProbAlpha * (isLikelyLateInsert ? 1.0 : 0.0) * 2 +
          (1 - histProbAlpha) * (hist.lateInsertProb ?? DEFAULT_LATE_SLOT_PROB),
        0.05,
        0.95
      );
    }

    // 3. 更新本次偵測的 EWMA（指數移動平均，近期速度權重較高）
    const alphaSess = 0.4;
    sess.samples.push(secPerNum);
    if (sess.samples.length > 30) sess.samples.shift();

    if (!isLikelyLateInsert) {
      sess.normalSamples.push(inferredNormalSec);
      if (sess.normalSamples.length > 30) sess.normalSamples.shift();
    }

    sess.ewmaEffectiveSec =
      sess.ewmaEffectiveSec === null
        ? secPerNum
        : alphaSess * secPerNum + (1 - alphaSess) * sess.ewmaEffectiveSec;

    sess.ewmaNormalSec =
      sess.ewmaNormalSec === null
        ? inferredNormalSec
        : alphaSess * inferredNormalSec + (1 - alphaSess) * sess.ewmaNormalSec;

    // 4. 更新並持久化歷史統計（作為往後開啟網頁推測的依據）
    const alphaHist = hist.totalSamples < 8 ? 0.3 : 0.15;
    hist.effectiveSecPerNum =
      hist.effectiveSecPerNum === null
        ? secPerNum
        : alphaHist * secPerNum + (1 - alphaHist) * hist.effectiveSecPerNum;

    hist.normalSec =
      hist.normalSec === null
        ? inferredNormalSec
        : alphaHist * inferredNormalSec + (1 - alphaHist) * hist.normalSec;

    hist.recentBaseSamples = [...(hist.recentBaseSamples || []), inferredNormalSec].slice(-20);
    hist.totalSamples = (hist.totalSamples || 0) + 1;
    hist.updatedAt = nowMs;

    historyStats[roomId] = hist;
    saveHistoryStats();
  }

  function predictWaitTime(roomId, remainingNums) {
    if (remainingNums <= 0) return null;

    const sess = sessionStats[roomId];
    const hist = historyStats[roomId];
    const sessCount = sess ? sess.samples.length : 0;
    const histCount = hist ? hist.totalSamples || 0 : 0;

    // 尚無任何本次或過往數據時，不臆測固定時間
    if (sessCount === 0 && histCount === 0) {
      return { ready: false, sessCount: 0, histCount: 0 };
    }

    // 融合「過往歷史基準」與「本次即時速度」：
    // 歷史權重最多佔 4 筆等價樣本，讓本次偵測累積 3~5 筆後會以當下看診節奏為主
    const priorWeight = hist && hist.normalSec ? Math.min(Math.max(histCount - sessCount, 1), 4) : 0;
    const sessWeight = sessCount > 0 ? sessCount * 1.5 : 0;

    let normalSec;
    if (sessCount > 0 && priorWeight > 0 && hist.normalSec) {
      normalSec =
        (priorWeight * hist.normalSec + sessWeight * sess.ewmaNormalSec) /
        (priorWeight + sessWeight);
    } else if (sessCount > 0) {
      normalSec = sess.ewmaNormalSec;
    } else {
      normalSec = hist.normalSec || hist.effectiveSecPerNum;
    }

    // 融合「過號插槽實際使用機率」（每兩號最多插 1 位過號）
    const histLateProb = hist && typeof hist.lateInsertProb === 'number'
      ? hist.lateInsertProb
      : DEFAULT_LATE_SLOT_PROB;
    let lateSlotProb = histLateProb;
    if (sess && sess.sessionLateProb !== null) {
      const wSess = Math.min(sess.lateChecks, 8);
      const wHist = Math.min(histCount, 4);
      lateSlotProb = (wHist * histLateProb + wSess * sess.sessionLateProb) / (wHist + wSess);
    }
    lateSlotProb = clamp(lateSlotProb, 0.05, 0.95);

    // 考量診所規則：每兩號最多插一位過號（但過號不一定每次都會回來）
    const possibleLateSlots = Math.floor(remainingNums / 2);
    const expectedLatePatients = possibleLateSlots * lateSlotProb;

    const minSec = remainingNums * normalSec; // 樂觀：期間皆無過號回診
    const expectedSec = (remainingNums + expectedLatePatients) * normalSec; // 動態綜合推估
    const maxSec = (remainingNums + possibleLateSlots) * normalSec; // 保守：每兩號皆有一位過號

    // 有效均速（換算成每跳 1 個正常號平均耗時，含預期過號）
    const effectiveMinPerNum = expectedSec / remainingNums / 60;

    return {
      ready: true,
      source: sessCount > 0 ? (histCount > sessCount ? 'blended' : 'session') : 'history',
      sessCount,
      histCount,
      expectedMin: Math.max(1, Math.round(expectedSec / 60)),
      minMin: Math.max(1, Math.round(minSec / 60)),
      maxMin: Math.max(1, Math.round(maxSec / 60)),
      etaTimeStr: formatEtaTime(Date.now() + expectedSec * 1000),
      effectiveMinPerNum,
      lateSlotProbPct: Math.round(lateSlotProb * 100)
    };
  }

  function formatEtaTime(timestampMs) {
    const d = new Date(timestampMs);
    const hh = String(d.getHours()).padStart(2, '0');
    const mm = String(d.getMinutes()).padStart(2, '0');
    return `${hh}:${mm}`;
  }

  // ---------- Speech Synthesis ----------
  function refreshVoices() {
    if (!('speechSynthesis' in window)) return;
    const list = window.speechSynthesis.getVoices();
    if (list && list.length > 0) {
      cachedVoices = list;
    }
  }

  function pickChineseVoice() {
    refreshVoices();
    if (!cachedVoices.length) return null;

    const priorities = [
      (v) => v.lang === 'zh-TW' && /google|hsiaochen|yunjhe|meijia/i.test(v.name),
      (v) => v.lang === 'zh-TW',
      (v) => /^zh[-_]tw/i.test(v.lang),
      (v) => /^zh[-_]hk/i.test(v.lang),
      (v) => /^zh/i.test(v.lang)
    ];

    for (const matcher of priorities) {
      const found = cachedVoices.find(matcher);
      if (found) return found;
    }
    return null;
  }

  function speakText(text, options = {}) {
    if (!('speechSynthesis' in window)) {
      addLog('瀏覽器不支援語音播報（Web Speech API）', 'warn');
      return;
    }

    const repeatCount = Math.max(1, Math.min(3, Number(options.repeat ?? config.repeat) || 1));
    const voice = pickChineseVoice();

    if (options.interrupt) {
      window.speechSynthesis.cancel();
    }

    for (let i = 0; i < repeatCount; i++) {
      const utter = new SpeechSynthesisUtterance(text);
      utter.lang = voice ? voice.lang : 'zh-TW';
      if (voice) utter.voice = voice;
      utter.rate = clamp(Number(config.rate) || 1.0, 0.6, 1.6);
      utter.volume = clamp(Number(config.volume) || 1.0, 0.1, 1.0);
      utter.pitch = 1.0;

      utter.onerror = (e) => {
        if (e.error !== 'interrupted' && e.error !== 'canceled') {
          addLog(`語音播報錯誤：${e.error}`, 'warn');
        }
      };

      window.speechSynthesis.speak(utter);
    }
  }

  function clamp(val, min, max) {
    return Math.min(max, Math.max(min, val));
  }

  // ---------- Room Discovery ----------
  function cleanSpeechName(rawLabel, fallbackIndex) {
    if (!rawLabel) return `第${fallbackIndex + 1}診`;
    const name = rawLabel
      .replace(/[（(][^）)]*[）)]/g, '') // 移除括號內備註，例如 (請提前五號報到)
      .replace(/看診號碼|目前看診|看診進度/g, '')
      .replace(/\s+/g, '')
      .trim();
    return name || rawLabel.trim();
  }

  function findLabelForSpan(spanEl, idx) {
    const row = spanEl.closest('.row') || spanEl.parentElement;
    if (row) {
      let sibling = row.previousElementSibling;
      let steps = 0;
      while (sibling && steps < 6) {
        if (sibling.querySelector && sibling.querySelector('span[id^="caller_"]')) {
          break;
        }
        const subtitle =
          sibling.querySelector &&
          (sibling.querySelector('.caller-subtitle') || sibling.querySelector('h2, h3'));
        if (subtitle && subtitle.textContent.trim()) {
          return subtitle.textContent.trim();
        }
        sibling = sibling.previousElementSibling;
        steps++;
      }
    }
    return `診間${idx + 1}`;
  }

  function parseCallNumber(rawText) {
    const trimmed = (rawText || '').trim();
    if (!trimmed || trimmed === '--' || trimmed === '-') return null;
    const match = trimmed.match(/\d+/);
    if (!match) return null;
    const num = parseInt(match[0], 10);
    return Number.isFinite(num) ? num : null;
  }

  function discoverRooms() {
    const container = document.querySelector('.callnum_box') || document;
    const spans = Array.from(container.querySelectorAll('span[id^="caller_"]'));
    const nowMs = Date.now();

    const prevMap = new Map(discoveredRooms.map((r) => [r.id, r]));
    const rooms = spans.map((el, idx) => {
      const id = el.id;
      const label = findLabelForSpan(el, idx);
      const speechName = cleanSpeechName(label, idx);
      const rawText = (el.textContent || '').trim();
      const num = parseCallNumber(rawText);
      const prev = prevMap.get(id);

      if (!config.rooms[id]) {
        config.rooms[id] = {
          selected: idx === 0,
          myNumber: ''
        };
      }

      // 初始化該診間本次偵測基準時間點
      ensureRoomSessionStats(id, num, nowMs);

      return {
        id,
        label,
        speechName,
        el,
        lastRaw: prev ? prev.lastRaw : rawText,
        lastNum: prev ? prev.lastNum : num
      };
    });

    discoveredRooms = rooms;
    return rooms;
  }

  // ---------- Change Detection & Announcement Logic ----------
  function getLeadCount() {
    const parsed = parseInt(config.leadCount, 10);
    return Number.isFinite(parsed) ? Math.max(0, parsed) : 6;
  }

  function evaluateRoomChange(room, newNum) {
    const roomCfg = config.rooms[room.id];
    if (!roomCfg || !roomCfg.selected) return;
    if (!monitoringActive) return;

    const myNum = parseCallNumber(roomCfg.myNumber);
    const leadCount = getLeadCount();

    let message = '';
    let level = 'info';

    if (myNum !== null) {
      const diff = myNum - newNum;
      if (diff >= 0 && diff <= leadCount) {
        // 接近或到號時
        message = `${room.speechName}${newNum}號，請到診所報到`;
        level = diff === 0 ? 'urgent' : 'alert';
      } else if (diff < 0 && diff >= -2) {
        if (config.mode === 'all' || diff === -1) {
          message = `${room.speechName}${newNum}號，已過號`;
          level = 'warn';
        }
      } else if (config.mode === 'all') {
        message = `${room.speechName}${newNum}號`;
      }
    } else if (config.mode === 'all') {
      message = `${room.speechName}${newNum}號`;
    }

    if (message) {
      speakText(message);
      addLog(message, level);
    }
  }

  function checkAllRooms(source = 'poll') {
    if (discoveredRooms.some((r) => !document.body.contains(r.el))) {
      discoverRooms();
      attachObservers();
      renderRoomList();
    }

    const nowMs = Date.now();
    let anyChanged = false;
    for (const room of discoveredRooms) {
      const rawText = (room.el.textContent || '').trim();
      const newNum = parseCallNumber(rawText);

      if (rawText !== room.lastRaw) {
        const oldNum = room.lastNum;
        room.lastRaw = rawText;
        room.lastNum = newNum;
        anyChanged = true;

        if (newNum !== null && newNum !== oldNum) {
          // 無論是否開啟語音，只要頁面開著就持續記錄各診間真實跳號速度
          recordTimingObservation(room.id, oldNum, newNum, nowMs);
          evaluateRoomChange(room, newNum);
        }
      }
    }

    if (anyChanged || source === 'init') {
      updateRoomBadges();
    }
    updateLastCheckTime();
  }

  function attachObservers() {
    observers.forEach((obs) => obs.disconnect());
    observers = [];

    for (const room of discoveredRooms) {
      const obs = new MutationObserver(() => {
        checkAllRooms('mutation');
      });
      obs.observe(room.el, {
        childList: true,
        characterData: true,
        subtree: true
      });
      observers.push(obs);
    }
  }

  function startPolling() {
    if (pollTimer) clearInterval(pollTimer);
    pollTimer = setInterval(() => checkAllRooms('poll'), POLL_INTERVAL_MS);
  }

  // ---------- UI Rendering ----------
  function injectStyles() {
    const css = `
      #mpvr-root {
        position: fixed;
        right: 16px;
        bottom: 16px;
        z-index: 999999;
        font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", "Microsoft JhengHei", "Noto Sans TC", sans-serif;
        font-size: 13px;
        color: #1f2937;
        line-height: 1.45;
      }
      #mpvr-root * {
        box-sizing: border-box;
      }
      .mpvr-card {
        width: 360px;
        max-width: calc(100vw - 24px);
        max-height: calc(100vh - 32px);
        display: flex;
        flex-direction: column;
        background: #ffffff;
        border: 1px solid #d1d5db;
        border-radius: 12px;
        box-shadow: 0 10px 30px rgba(0, 0, 0, 0.18);
        overflow: hidden;
      }
      .mpvr-header {
        display: flex;
        align-items: center;
        justify-content: space-between;
        padding: 10px 12px;
        background: #1e3a8a;
        color: #ffffff;
        cursor: pointer;
        user-select: none;
      }
      .mpvr-title-wrap {
        display: flex;
        align-items: center;
        gap: 8px;
        font-weight: 600;
        font-size: 14px;
      }
      .mpvr-dot {
        width: 9px;
        height: 9px;
        border-radius: 50%;
        background: #9ca3af;
        flex-shrink: 0;
      }
      .mpvr-dot.active {
        background: #34d399;
        box-shadow: 0 0 0 3px rgba(52, 211, 153, 0.35);
      }
      .mpvr-toggle-collapse {
        background: rgba(255, 255, 255, 0.16);
        border: none;
        color: #ffffff;
        border-radius: 6px;
        padding: 2px 8px;
        font-size: 12px;
        cursor: pointer;
      }
      .mpvr-toggle-collapse:hover {
        background: rgba(255, 255, 255, 0.28);
      }
      .mpvr-body {
        padding: 12px;
        overflow-y: auto;
        display: flex;
        flex-direction: column;
        gap: 10px;
      }
      .mpvr-card.collapsed .mpvr-body {
        display: none;
      }
      .mpvr-actions {
        display: flex;
        gap: 8px;
      }
      .mpvr-btn {
        border: none;
        border-radius: 8px;
        padding: 8px 10px;
        font-size: 13px;
        font-weight: 600;
        cursor: pointer;
        transition: background 0.15s ease;
      }
      .mpvr-btn-primary {
        flex: 1;
        background: #2563eb;
        color: #ffffff;
      }
      .mpvr-btn-primary:hover {
        background: #1d4ed8;
      }
      .mpvr-btn-primary.active {
        background: #dc2626;
      }
      .mpvr-btn-primary.active:hover {
        background: #b91c1c;
      }
      .mpvr-btn-secondary {
        background: #f3f4f6;
        color: #1f2937;
        border: 1px solid #d1d5db;
      }
      .mpvr-btn-secondary:hover {
        background: #e5e7eb;
      }
      .mpvr-btn-link {
        background: none;
        border: none;
        padding: 0;
        color: #6b7280;
        font-size: 11px;
        text-decoration: underline;
        cursor: pointer;
      }
      .mpvr-btn-link:hover {
        color: #dc2626;
      }
      .mpvr-section {
        border: 1px solid #e5e7eb;
        border-radius: 8px;
        padding: 8px 10px;
        background: #f9fafb;
      }
      .mpvr-section-title {
        font-weight: 600;
        font-size: 12px;
        color: #4b5563;
        margin-bottom: 6px;
        display: flex;
        justify-content: space-between;
        align-items: center;
      }
      .mpvr-room-item {
        display: flex;
        flex-direction: column;
        gap: 5px;
        padding: 7px 0;
        border-bottom: 1px dashed #e5e7eb;
      }
      .mpvr-room-item:last-child {
        border-bottom: none;
        padding-bottom: 0;
      }
      .mpvr-room-top {
        display: flex;
        align-items: center;
        justify-content: space-between;
        gap: 8px;
      }
      .mpvr-room-label {
        display: flex;
        align-items: center;
        gap: 6px;
        cursor: pointer;
        font-weight: 600;
        margin: 0;
      }
      .mpvr-room-num {
        font-weight: 700;
        color: #dc2626;
        background: #fee2e2;
        padding: 1px 7px;
        border-radius: 999px;
        font-size: 12px;
        white-space: nowrap;
      }
      .mpvr-room-num.inactive {
        color: #6b7280;
        background: #e5e7eb;
      }
      .mpvr-room-sub {
        display: flex;
        align-items: center;
        justify-content: space-between;
        gap: 6px;
        padding-left: 20px;
        font-size: 12px;
        color: #4b5563;
      }
      .mpvr-eta-box {
        margin-left: 20px;
        padding: 5px 8px;
        border-radius: 6px;
        background: #eff6ff;
        border: 1px solid #bfdbfe;
        color: #1e3a8a;
        font-size: 11.5px;
        display: none;
        flex-direction: column;
        gap: 2px;
      }
      .mpvr-eta-main {
        font-weight: 600;
      }
      .mpvr-eta-meta {
        font-size: 10.5px;
        color: #475569;
      }
      .mpvr-num-input {
        width: 72px;
        padding: 2px 6px;
        border: 1px solid #d1d5db;
        border-radius: 6px;
        font-size: 12px;
        background: #ffffff;
        color: #111827;
      }
      .mpvr-status-tag {
        font-size: 11px;
        font-weight: 600;
        padding: 1px 6px;
        border-radius: 4px;
      }
      .mpvr-status-tag.alert {
        background: #fef3c7;
        color: #b45309;
      }
      .mpvr-status-tag.urgent {
        background: #fee2e2;
        color: #b91c1c;
      }
      .mpvr-radio-group {
        display: flex;
        flex-direction: column;
        gap: 4px;
      }
      .mpvr-radio-label {
        display: flex;
        align-items: center;
        gap: 6px;
        cursor: pointer;
        margin: 0;
        font-weight: normal;
      }
      .mpvr-inline-row {
        display: flex;
        align-items: center;
        justify-content: space-between;
        gap: 8px;
        margin-top: 6px;
        font-size: 12px;
      }
      .mpvr-hint {
        font-size: 11px;
        color: #b45309;
        background: #fffbeb;
        border: 1px solid #fde68a;
        border-radius: 6px;
        padding: 5px 7px;
        margin-top: 6px;
      }
      .mpvr-sliders {
        display: grid;
        grid-template-columns: 1fr 1fr;
        gap: 8px;
        font-size: 12px;
      }
      .mpvr-slider-item {
        display: flex;
        flex-direction: column;
        gap: 2px;
      }
      .mpvr-slider-item input[type="range"] {
        width: 100%;
      }
      .mpvr-logs {
        max-height: 92px;
        overflow-y: auto;
        font-size: 11px;
        display: flex;
        flex-direction: column;
        gap: 3px;
      }
      .mpvr-log-entry {
        padding: 3px 5px;
        border-radius: 4px;
        background: #ffffff;
        border-left: 3px solid #93c5fd;
      }
      .mpvr-log-entry.alert {
        border-left-color: #f59e0b;
        background: #fffbeb;
      }
      .mpvr-log-entry.urgent {
        border-left-color: #ef4444;
        background: #fef2f2;
      }
      .mpvr-log-entry.warn {
        border-left-color: #f97316;
        background: #fff7ed;
      }
      .mpvr-footer {
        display: flex;
        justify-content: space-between;
        align-items: center;
        font-size: 11px;
        color: #6b7280;
      }
    `;

    if (typeof GM_addStyle === 'function') {
      GM_addStyle(css);
    } else {
      const style = document.createElement('style');
      style.textContent = css;
      document.head.appendChild(style);
    }
  }

  function createPanel() {
    if (document.getElementById('mpvr-root')) return;

    const root = document.createElement('div');
    root.id = 'mpvr-root';
    root.innerHTML = `
      <div class="mpvr-card ${config.collapsed ? 'collapsed' : ''}" id="mpvr-card">
        <div class="mpvr-header" id="mpvr-header">
          <div class="mpvr-title-wrap">
            <span class="mpvr-dot" id="mpvr-dot"></span>
            <span>🔊 看診語音報號助手 v1.1</span>
          </div>
          <button type="button" class="mpvr-toggle-collapse" id="mpvr-collapse-btn">
            ${config.collapsed ? '展開' : '收合'}
          </button>
        </div>

        <div class="mpvr-body">
          <div class="mpvr-actions">
            <button type="button" class="mpvr-btn mpvr-btn-primary" id="mpvr-toggle-btn">
              ▶ 開始語音報號
            </button>
            <button type="button" class="mpvr-btn mpvr-btn-secondary" id="mpvr-test-btn">
              測試語音
            </button>
          </div>

          <div class="mpvr-section">
            <div class="mpvr-section-title">
              <span>1. 選擇監控診間 &amp; 動態時間預測</span>
              <button type="button" class="mpvr-btn-link" id="mpvr-reset-stats-btn" title="清除本診所累積的歷史看診速度紀錄">
                重設歷史速度
              </button>
            </div>
            <div id="mpvr-room-list"></div>
          </div>

          <div class="mpvr-section">
            <div class="mpvr-section-title">2. 語音提醒規則</div>
            <div class="mpvr-radio-group">
              <label class="mpvr-radio-label">
                <input type="radio" name="mpvr-mode" value="all" ${config.mode === 'all' ? 'checked' : ''} />
                <span>每跳一號都語音報號（接近時加播報到提醒）</span>
              </label>
              <label class="mpvr-radio-label">
                <input type="radio" name="mpvr-mode" value="near" ${config.mode === 'near' ? 'checked' : ''} />
                <span>僅在靠近我的號碼時才開始報號</span>
              </label>
            </div>
            <div class="mpvr-inline-row">
              <span>提前幾號提醒該去診所報到：</span>
              <label style="margin:0; font-weight:normal;">
                前 <input type="number" id="mpvr-lead-input" class="mpvr-num-input" style="width:54px;" min="0" max="50" value="${config.leadCount}" /> 號
              </label>
            </div>
            <div id="mpvr-near-hint" class="mpvr-hint" style="display:none;">
              已選擇「靠近再報」，請在上方所選診間填入「我的號碼」才會觸發語音提醒。
            </div>
          </div>

          <div class="mpvr-section">
            <div class="mpvr-section-title">3. 語音參數</div>
            <div class="mpvr-sliders">
              <div class="mpvr-slider-item">
                <span>語速：<strong id="mpvr-rate-val">${Number(config.rate).toFixed(1)}x</strong></span>
                <input type="range" id="mpvr-rate-input" min="0.7" max="1.5" step="0.1" value="${config.rate}" />
              </div>
              <div class="mpvr-slider-item">
                <span>音量：<strong id="mpvr-vol-val">${Math.round(Number(config.volume) * 100)}%</strong></span>
                <input type="range" id="mpvr-vol-input" min="0.2" max="1.0" step="0.1" value="${config.volume}" />
              </div>
            </div>
            <div class="mpvr-inline-row">
              <span>每次跳號播報次數：</span>
              <select id="mpvr-repeat-select" class="mpvr-num-input" style="width:76px;">
                <option value="1" ${Number(config.repeat) === 1 ? 'selected' : ''}>1 次</option>
                <option value="2" ${Number(config.repeat) === 2 ? 'selected' : ''}>2 次</option>
              </select>
            </div>
          </div>

          <div class="mpvr-section">
            <div class="mpvr-section-title">最近播報紀錄</div>
            <div class="mpvr-logs" id="mpvr-logs">
              <div style="color:#9ca3af;">尚無播報紀錄，請點擊「開始語音報號」啟用。</div>
            </div>
          </div>

          <div class="mpvr-footer">
            <span id="mpvr-status-text">狀態：待命（尚未啟用語音）</span>
            <span id="mpvr-last-check">檢查：--:--:--</span>
          </div>
        </div>
      </div>
    `;

    document.body.appendChild(root);
    bindPanelEvents();
    renderRoomList();
    updateNearHint();
  }

  function bindPanelEvents() {
    const card = document.getElementById('mpvr-card');
    const header = document.getElementById('mpvr-header');
    const collapseBtn = document.getElementById('mpvr-collapse-btn');
    const toggleBtn = document.getElementById('mpvr-toggle-btn');
    const testBtn = document.getElementById('mpvr-test-btn');
    const resetStatsBtn = document.getElementById('mpvr-reset-stats-btn');
    const leadInput = document.getElementById('mpvr-lead-input');
    const rateInput = document.getElementById('mpvr-rate-input');
    const volInput = document.getElementById('mpvr-vol-input');
    const repeatSelect = document.getElementById('mpvr-repeat-select');

    const toggleCollapse = () => {
      config.collapsed = !config.collapsed;
      card.classList.toggle('collapsed', config.collapsed);
      collapseBtn.textContent = config.collapsed ? '展開' : '收合';
      saveConfig();
    };

    header.addEventListener('click', toggleCollapse);

    toggleBtn.addEventListener('click', () => {
      monitoringActive = !monitoringActive;
      updateMonitoringUI();

      if (monitoringActive) {
        const nowMs = Date.now();
        discoveredRooms.forEach((r) => {
          r.lastRaw = (r.el.textContent || '').trim();
          r.lastNum = parseCallNumber(r.lastRaw);
          // 若尚未有基準點，從啟用時刻開始記錄
          const sess = ensureRoomSessionStats(r.id, r.lastNum, nowMs);
          if (sess.lastChangeTs === null && r.lastNum !== null) {
            sess.lastNum = r.lastNum;
            sess.lastChangeTs = nowMs;
          }
        });
        const selectedNames = discoveredRooms
          .filter((r) => config.rooms[r.id]?.selected)
          .map((r) => r.speechName);

        const startMsg = selectedNames.length
          ? `開始監控${selectedNames.join('、')}`
          : '請勾選至少一個診間';
        speakText(startMsg, { interrupt: true, repeat: 1 });
        addLog(startMsg, 'info');
      } else {
        if ('speechSynthesis' in window) window.speechSynthesis.cancel();
        addLog('已暫停語音報號', 'info');
      }
    });

    testBtn.addEventListener('click', () => {
      const sampleRoom =
        discoveredRooms.find((r) => config.rooms[r.id]?.selected) || discoveredRooms[0];
      const name = sampleRoom ? sampleRoom.speechName : '一診';
      const num = sampleRoom && sampleRoom.lastNum !== null ? sampleRoom.lastNum : 33;
      const sample = `${name}${num}號，請到診所報到`;
      speakText(sample, { interrupt: true, repeat: 1 });
      addLog(`測試語音：${sample}`, 'info');
    });

    resetStatsBtn.addEventListener('click', () => {
      if (!confirm('確定要清除本診所過往累積的看診速度歷史資料嗎？')) return;
      historyStats = {};
      sessionStats = {};
      saveHistoryStats();
      const nowMs = Date.now();
      discoveredRooms.forEach((r) => ensureRoomSessionStats(r.id, r.lastNum, nowMs));
      updateRoomBadges();
      addLog('已重設歷史看診速度紀錄', 'info');
    });

    document.querySelectorAll('input[name="mpvr-mode"]').forEach((radio) => {
      radio.addEventListener('change', (e) => {
        config.mode = e.target.value;
        saveConfig();
        updateNearHint();
      });
    });

    leadInput.addEventListener('change', () => {
      const parsed = parseInt(leadInput.value, 10);
      const val = Number.isFinite(parsed) ? clamp(parsed, 0, 50) : 6;
      config.leadCount = val;
      leadInput.value = val;
      saveConfig();
      updateRoomBadges();
    });

    rateInput.addEventListener('input', () => {
      config.rate = parseFloat(rateInput.value);
      document.getElementById('mpvr-rate-val').textContent = `${config.rate.toFixed(1)}x`;
      saveConfig();
    });

    volInput.addEventListener('input', () => {
      config.volume = parseFloat(volInput.value);
      document.getElementById('mpvr-vol-val').textContent = `${Math.round(config.volume * 100)}%`;
      saveConfig();
    });

    repeatSelect.addEventListener('change', () => {
      config.repeat = parseInt(repeatSelect.value, 10) || 1;
      saveConfig();
    });
  }

  function renderRoomList() {
    const listEl = document.getElementById('mpvr-room-list');
    if (!listEl) return;

    if (!discoveredRooms.length) {
      listEl.innerHTML = `<div style="color:#6b7280;">目前未偵測到診間號碼元素。</div>`;
      return;
    }

    listEl.innerHTML = '';
    for (const room of discoveredRooms) {
      const roomCfg = config.rooms[room.id] || { selected: false, myNumber: '' };
      const item = document.createElement('div');
      item.className = 'mpvr-room-item';
      item.dataset.roomId = room.id;

      item.innerHTML = `
        <div class="mpvr-room-top">
          <label class="mpvr-room-label">
            <input type="checkbox" class="mpvr-room-check" ${roomCfg.selected ? 'checked' : ''} />
            <span>${escapeHtml(room.speechName)}</span>
          </label>
          <span class="mpvr-room-num ${room.lastNum === null ? 'inactive' : ''}" data-role="num">
            目前：${escapeHtml(room.lastRaw || '--')}
          </span>
        </div>
        <div class="mpvr-room-sub">
          <label style="margin:0; font-weight:normal;">
            我的號碼：
            <input type="number" class="mpvr-num-input mpvr-my-num" placeholder="選填" min="1" value="${escapeHtml(roomCfg.myNumber)}" />
          </label>
          <span class="mpvr-status-tag" data-role="proximity" style="display:none;"></span>
        </div>
        <div class="mpvr-eta-box" data-role="eta"></div>
      `;

      const checkEl = item.querySelector('.mpvr-room-check');
      const myNumEl = item.querySelector('.mpvr-my-num');

      checkEl.addEventListener('change', () => {
        config.rooms[room.id] = {
          ...(config.rooms[room.id] || {}),
          selected: checkEl.checked
        };
        saveConfig();
        updateNearHint();
        updateRoomBadges();
      });

      myNumEl.addEventListener('input', () => {
        config.rooms[room.id] = {
          ...(config.rooms[room.id] || {}),
          myNumber: myNumEl.value.trim()
        };
        saveConfig();
        updateNearHint();
        updateRoomBadges();
      });

      listEl.appendChild(item);
    }

    updateRoomBadges();
  }

  function updateRoomBadges() {
    const leadCount = getLeadCount();

    for (const room of discoveredRooms) {
      const item = document.querySelector(`.mpvr-room-item[data-room-id="${CSS.escape(room.id)}"]`);
      if (!item) continue;

      const numBadge = item.querySelector('[data-role="num"]');
      const proxTag = item.querySelector('[data-role="proximity"]');
      const etaBox = item.querySelector('[data-role="eta"]');
      const roomCfg = config.rooms[room.id] || {};
      const myNum = parseCallNumber(roomCfg.myNumber);

      if (numBadge) {
        numBadge.textContent = `目前：${room.lastRaw || '--'}`;
        numBadge.classList.toggle('inactive', room.lastNum === null);
      }

      if (proxTag) {
        if (myNum !== null && room.lastNum !== null) {
          const diff = myNum - room.lastNum;
          if (diff === 0) {
            proxTag.textContent = '已到號！請報到';
            proxTag.className = 'mpvr-status-tag urgent';
            proxTag.style.display = 'inline-block';
          } else if (diff > 0 && diff <= leadCount) {
            proxTag.textContent = `剩 ${diff} 號，請報到`;
            proxTag.className = 'mpvr-status-tag alert';
            proxTag.style.display = 'inline-block';
          } else if (diff > leadCount) {
            proxTag.textContent = `還差 ${diff} 號`;
            proxTag.className = 'mpvr-status-tag';
            proxTag.style.display = 'inline-block';
          } else {
            proxTag.textContent = `已過 ${Math.abs(diff)} 號`;
            proxTag.className = 'mpvr-status-tag urgent';
            proxTag.style.display = 'inline-block';
          }
        } else {
          proxTag.style.display = 'none';
        }
      }

      if (etaBox) {
        if (myNum !== null && room.lastNum !== null && myNum > room.lastNum) {
          const diff = myNum - room.lastNum;
          const pred = predictWaitTime(room.id, diff);
          etaBox.style.display = 'flex';
          if (pred && pred.ready) {
            const srcLabel =
              pred.source === 'blended'
                ? `本次 ${pred.sessCount} 筆 + 歷史 ${pred.histCount} 筆`
                : pred.source === 'session'
                  ? `本次偵測 ${pred.sessCount} 筆`
                  : `依過往歷史 ${pred.histCount} 筆`;
            const rangeText =
              pred.minMin === pred.maxMin
                ? `約 ${pred.expectedMin} 分`
                : `${pred.minMin}~${pred.maxMin} 分`;
            etaBox.innerHTML = `
              <div class="mpvr-eta-main">⏱ 預估等待約 ${pred.expectedMin} 分鐘（約 ${pred.etaTimeStr} 到號）</div>
              <div class="mpvr-eta-meta">
                區間 ${rangeText}（含過號估 ${pred.lateSlotProbPct}%）｜均速 ${pred.effectiveMinPerNum.toFixed(1)} 分/號｜${srcLabel}
              </div>
            `;
          } else {
            etaBox.innerHTML = `
              <div class="mpvr-eta-main">⏱ 動態學習中：等待下一次跳號後開始預測</div>
              <div class="mpvr-eta-meta">已考量每兩號插一過號規則，累積跳號後將自動保存為往後依據</div>
            `;
          }
        } else {
          etaBox.style.display = 'none';
        }
      }
    }
  }

  function updateMonitoringUI() {
    const dot = document.getElementById('mpvr-dot');
    const toggleBtn = document.getElementById('mpvr-toggle-btn');
    const statusText = document.getElementById('mpvr-status-text');

    if (dot) dot.classList.toggle('active', monitoringActive);
    if (toggleBtn) {
      toggleBtn.classList.toggle('active', monitoringActive);
      toggleBtn.textContent = monitoringActive ? '⏸ 暫停語音報號' : '▶ 開始語音報號';
    }
    if (statusText) {
      statusText.textContent = monitoringActive
        ? '狀態：語音監控中'
        : '狀態：待命（尚未啟用語音）';
    }
  }

  function updateNearHint() {
    const hint = document.getElementById('mpvr-near-hint');
    if (!hint) return;
    const anySelectedHasMyNum = discoveredRooms.some(
      (r) => config.rooms[r.id]?.selected && parseCallNumber(config.rooms[r.id]?.myNumber) !== null
    );
    hint.style.display = config.mode === 'near' && !anySelectedHasMyNum ? 'block' : 'none';
  }

  function updateLastCheckTime() {
    const el = document.getElementById('mpvr-last-check');
    if (!el) return;
    const now = new Date();
    el.textContent = `檢查：${now.toTimeString().slice(0, 8)}`;
  }

  function addLog(text, level = 'info') {
    const time = new Date().toTimeString().slice(0, 8);
    logs.unshift({ time, text, level });
    if (logs.length > MAX_LOGS) logs.pop();

    const logsEl = document.getElementById('mpvr-logs');
    if (!logsEl) return;
    logsEl.innerHTML = logs
      .map(
        (l) =>
          `<div class="mpvr-log-entry ${escapeHtml(l.level)}"><strong>${l.time}</strong> ${escapeHtml(l.text)}</div>`
      )
      .join('');
  }

  function escapeHtml(str) {
    return String(str ?? '')
      .replace(/&/g, '&amp;')
      .replace(/</g, '&lt;')
      .replace(/>/g, '&gt;')
      .replace(/"/g, '&quot;');
  }

  // ---------- Bootstrap ----------
  function init() {
    if ('speechSynthesis' in window) {
      refreshVoices();
      window.speechSynthesis.addEventListener('voiceschanged', refreshVoices);
    }

    injectStyles();
    discoverRooms();
    createPanel();
    attachObservers();
    startPolling();
    checkAllRooms('init');

    setTimeout(() => {
      if (discoveredRooms.length === 0) {
        discoverRooms();
        attachObservers();
        renderRoomList();
        checkAllRooms('init');
      }
    }, 1500);
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', init);
  } else {
    init();
  }
})();
