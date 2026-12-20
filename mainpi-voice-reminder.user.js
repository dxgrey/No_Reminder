// ==UserScript==
// @name         Mainpi 看診進度語音報號助手
// @namespace    https://github.com/dxgrey/No_Reminder
// @version      1.4.0
// @description  在 mainpi.com 看診進度頁選擇監控診間、中文自然語音報號、靜音原網頁非勾選叮咚聲，並於左側提供防重疊、自動追蹤與目標縮尺的動態看診時間軸與預測圖表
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

  // 使用跨網址（/query 與 /query?i=851 共用）且以診間唯一 ID（如 caller_851-0）分開保存的 key
  const LEGACY_PAGE_KEY = `${location.pathname}${location.search}`;
  const CONFIG_KEY = 'mpvr_cfg_global_v2';
  const STATS_KEY = 'mpvr_stats_global_v2';
  const TIMELINE_KEY = 'mpvr_timeline_global_v2';

  const POLL_INTERVAL_MS = 2000;
  const MAX_LOGS = 8;
  const TIMELINE_TTL_MS = 8 * 60 * 60 * 1000; // 同日 8 小時內保留時間軸

  // 時間預測與過號判斷參數
  const QUICK_SKIP_SEC = 15; // 停留 <= 15 秒即換下一號（如 42 秒換 43）視為瞬間過號
  const MIN_VALID_CONSULT_SEC = 15; // 計入正常看診耗時的最低秒數（排除瞬間無人跳號）
  const MAX_VALID_STEP_SEC = 2700; // 超過 45 分鐘視為休診間隔
  const MAX_VALID_JUMP = 10;
  const LATE_INSERT_RATIO_MIN = 1.65;
  const LATE_INSERT_RATIO_MAX = 3.5;
  const DEFAULT_LATE_SLOT_PROB = 0.35;

  const DEFAULT_CONFIG = {
    mode: 'all', // 'all' | 'near'
    leadCount: 6,
    rate: 1.0,
    volume: 1.0,
    repeat: 1,
    mutePageAudio: true, // 預設靜音原網頁內建叮咚聲，避免未勾選診間發出聲音
    collapsed: false,
    chartCollapsed: false,
    chartOrientation: 'horizontal', // 'horizontal' | 'vertical'
    chartRoomId: '',
    rooms: {} // { [roomId]: { selected: boolean, myNumber: string } }
  };

  // Runtime state
  let config = loadAndMigrateConfig();
  let historyStats = loadAndMigrateHistoryStats();
  let timelineStore = loadAndMigrateTimelineStore();
  let sessionStats = {};

  let monitoringActive = false;
  let discoveredRooms = [];
  let observers = [];
  let pollTimer = null;
  let logs = [];
  let cachedVoices = [];
  let chartAutoFollow = true;

  // ---------- Storage Helpers & Migration ----------
  function structuredCloneSafe(obj) {
    return JSON.parse(JSON.stringify(obj));
  }

  function getTodayDateStr() {
    const d = new Date();
    return `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, '0')}-${String(d.getDate()).padStart(2, '0')}`;
  }

  function loadJsonRaw(key) {
    try {
      let raw = null;
      if (typeof GM_getValue === 'function') {
        raw = GM_getValue(key, null);
      } else {
        raw = localStorage.getItem(key);
      }
      if (!raw) return null;
      return typeof raw === 'string' ? JSON.parse(raw) : raw;
    } catch (err) {
      console.warn(`[MPVR] 讀取 ${key} 失敗:`, err);
      return null;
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

  function loadAndMigrateConfig() {
    const v2 = loadJsonRaw(CONFIG_KEY);
    if (v2 && typeof v2 === 'object') {
      return {
        ...structuredCloneSafe(DEFAULT_CONFIG),
        ...v2,
        rooms: { ...(v2.rooms || {}) }
      };
    }
    // 嘗試從舊版 key 搬移設定
    const legacy = loadJsonRaw(`mpvr_cfg_${LEGACY_PAGE_KEY}`) || loadJsonRaw('mpvr_cfg_/query?i=851') || loadJsonRaw('mpvr_cfg_/query');
    const merged = {
      ...structuredCloneSafe(DEFAULT_CONFIG),
      ...(legacy || {}),
      rooms: { ...((legacy && legacy.rooms) || {}) }
    };
    saveJson(CONFIG_KEY, merged);
    return merged;
  }

  function loadAndMigrateHistoryStats() {
    const v2 = loadJsonRaw(STATS_KEY);
    if (v2 && typeof v2 === 'object') return v2;

    const legacy =
      loadJsonRaw(`mpvr_stats_${LEGACY_PAGE_KEY}`) ||
      loadJsonRaw('mpvr_stats_/query?i=851') ||
      loadJsonRaw('mpvr_stats_/query') ||
      {};
    if (Object.keys(legacy).length > 0) {
      saveJson(STATS_KEY, legacy);
    }
    return legacy;
  }

  function loadAndMigrateTimelineStore() {
    const raw =
      loadJsonRaw(TIMELINE_KEY) ||
      loadJsonRaw(`mpvr_timeline_${LEGACY_PAGE_KEY}`) ||
      loadJsonRaw('mpvr_timeline_/query?i=851') ||
      loadJsonRaw('mpvr_timeline_/query') ||
      {};

    const now = Date.now();
    const today = getTodayDateStr();
    const cleaned = {};

    for (const [roomId, data] of Object.entries(raw || {})) {
      if (!data) continue;
      const sameDay = !data.dateStr || data.dateStr === today;
      const withinTtl = data.updatedAt && now - data.updatedAt < TIMELINE_TTL_MS;
      if (sameDay && withinTtl) {
        cleaned[roomId] = {
          dateStr: today,
          highWaterMark: data.highWaterMark ?? null,
          lateList: Array.isArray(data.lateList) ? data.lateList : [],
          events: Array.isArray(data.events) ? data.events : [],
          updatedAt: data.updatedAt
        };
      }
    }
    saveJson(TIMELINE_KEY, cleaned);
    return cleaned;
  }

  function saveConfig() {
    saveJson(CONFIG_KEY, config);
  }

  function saveHistoryStats() {
    saveJson(STATS_KEY, historyStats);
  }

  function saveTimelineStore() {
    saveJson(TIMELINE_KEY, timelineStore);
  }

  // ---------- Suppress Mainpi Page Built-in Ding-Dong Audio ----------
  function setupPageAudioMuter() {
    const applyMuteToDomAudio = () => {
      document.querySelectorAll('audio, video').forEach((el) => {
        el.muted = Boolean(config.mutePageAudio);
      });
    };

    try {
      const origPlay = HTMLMediaElement.prototype.play;
      if (origPlay && !origPlay.__mpvrWrapped) {
        const wrapped = function (...args) {
          if (config.mutePageAudio) {
            this.muted = true;
            return Promise.resolve();
          }
          return origPlay.apply(this, args);
        };
        wrapped.__mpvrWrapped = true;
        HTMLMediaElement.prototype.play = wrapped;
      }
    } catch (err) {
      console.warn('[MPVR] 無法攔截原網頁音訊播放:', err);
    }

    applyMuteToDomAudio();
    return applyMuteToDomAudio;
  }

  let applyDomAudioMute = () => {};

  // ---------- Chinese Number Formatting for Speech ----------
  function numberToChinese(num) {
    const n = parseInt(num, 10);
    if (!Number.isFinite(n) || n < 0) return String(num);
    const digits = ['零', '一', '二', '三', '四', '五', '六', '七', '八', '九'];
    if (n < 10) return digits[n];
    if (n < 20) return '十' + (n % 10 === 0 ? '' : digits[n % 10]);
    if (n < 100) {
      const tens = Math.floor(n / 10);
      const ones = n % 10;
      return digits[tens] + '十' + (ones === 0 ? '' : digits[ones]);
    }
    if (n < 1000) {
      const hundreds = Math.floor(n / 100);
      const rem = n % 100;
      if (rem === 0) return digits[hundreds] + '百';
      if (rem < 10) return digits[hundreds] + '百零' + digits[rem];
      if (rem < 20) return digits[hundreds] + '百一十' + (rem % 10 === 0 ? '' : digits[rem % 10]);
      return digits[hundreds] + '百' + numberToChinese(rem);
    }
    if (n < 10000) {
      const thousands = Math.floor(n / 1000);
      const rem = n % 1000;
      if (rem === 0) return digits[thousands] + '千';
      if (rem < 100) return digits[thousands] + '千零' + numberToChinese(rem);
      return digits[thousands] + '千' + numberToChinese(rem);
    }
    return String(n);
  }

  // ---------- Timeline & Late-Patient Tracking ----------
  function ensureRoomTimeline(roomId, currentNum, nowMs) {
    const today = getTodayDateStr();
    if (!timelineStore[roomId] || timelineStore[roomId].dateStr !== today) {
      timelineStore[roomId] = {
        dateStr: today,
        highWaterMark: currentNum,
        lateList: [],
        events:
          currentNum !== null
            ? [{ num: currentNum, ts: nowMs, isLateReturn: false, isQuickSkip: false, durationSec: null }]
            : [],
        updatedAt: nowMs
      };
      saveTimelineStore();
      return timelineStore[roomId];
    }

    const tl = timelineStore[roomId];
    if (currentNum !== null) {
      const lastEvt = tl.events[tl.events.length - 1];
      if (!lastEvt) {
        tl.events.push({ num: currentNum, ts: nowMs, isLateReturn: false, isQuickSkip: false, durationSec: null });
        tl.highWaterMark = currentNum;
        tl.updatedAt = nowMs;
        saveTimelineStore();
      } else if (lastEvt.num !== currentNum) {
        recordTimelineEvent(roomId, currentNum, nowMs);
      }
    }
    return tl;
  }

  function recordTimelineEvent(roomId, newNum, nowMs) {
    if (newNum === null) {
      return { isLateReturn: false, prevWasQuickSkip: false, advancedNormalBy: 0 };
    }

    const today = getTodayDateStr();
    if (!timelineStore[roomId] || timelineStore[roomId].dateStr !== today) {
      timelineStore[roomId] = {
        dateStr: today,
        highWaterMark: newNum,
        lateList: [],
        events: [{ num: newNum, ts: nowMs, isLateReturn: false, isQuickSkip: false, durationSec: null }],
        updatedAt: nowMs
      };
      saveTimelineStore();
      return { isLateReturn: false, prevWasQuickSkip: false, advancedNormalBy: 0 };
    }

    const tl = timelineStore[roomId];
    const prevEvt = tl.events[tl.events.length - 1];
    if (prevEvt && prevEvt.num === newNum) {
      return { isLateReturn: false, prevWasQuickSkip: false, advancedNormalBy: 0 };
    }

    let prevWasQuickSkip = false;

    // 結算上一號的實際看診時間，並判斷是否為「瞬間切換（無人到場而過號）」
    if (prevEvt && prevEvt.durationSec === null) {
      const dur = Math.max(0, (nowMs - prevEvt.ts) / 1000);
      prevEvt.durationSec = dur <= MAX_VALID_STEP_SEC ? dur : null;

      if (
        !prevEvt.isLateReturn &&
        dur > 0 &&
        dur <= QUICK_SKIP_SEC &&
        newNum > prevEvt.num
      ) {
        prevEvt.isQuickSkip = true;
        prevWasQuickSkip = true;
        if (!tl.lateList.includes(prevEvt.num)) {
          tl.lateList.push(prevEvt.num);
          tl.lateList.sort((a, b) => a - b);
        }
      }
    }

    let isLateReturn = false;
    let advancedNormalBy = 0;

    if (tl.highWaterMark === null) {
      tl.highWaterMark = newNum;
    } else if (newNum < tl.highWaterMark) {
      if (tl.highWaterMark - newNum > 80) {
        // 跨診次號碼重設
        tl.highWaterMark = newNum;
        tl.lateList = [];
        tl.events = [];
      } else {
        // 過號回診！標記在時間軸並從過號列表移除
        isLateReturn = true;
        const idx = tl.lateList.indexOf(newNum);
        if (idx !== -1) {
          tl.lateList.splice(idx, 1);
        }
      }
    } else if (newNum > tl.highWaterMark) {
      advancedNormalBy = newNum - tl.highWaterMark;
      // 直接跳號（例如 41 -> 43），將中間跳過的號碼加入過號列表
      if (advancedNormalBy > 1 && advancedNormalBy <= 15) {
        for (let skipped = tl.highWaterMark + 1; skipped < newNum; skipped++) {
          if (!tl.lateList.includes(skipped)) {
            tl.lateList.push(skipped);
          }
        }
        tl.lateList.sort((a, b) => a - b);
      }
      tl.highWaterMark = newNum;
    }

    tl.events.push({
      num: newNum,
      ts: nowMs,
      isLateReturn,
      isQuickSkip: false,
      durationSec: null
    });

    if (tl.events.length > 100) {
      tl.events.shift();
    }
    tl.updatedAt = nowMs;
    saveTimelineStore();

    return { isLateReturn, prevWasQuickSkip, advancedNormalBy };
  }

  // ---------- Dynamic ETA Prediction Engine ----------
  function ensureRoomSessionStats(roomId, currentNum, nowMs) {
    if (!sessionStats[roomId]) {
      sessionStats[roomId] = {
        lastNum: currentNum,
        lastChangeTs: currentNum !== null ? nowMs : null,
        lastWasLateReturn: false,
        samples: [],
        normalSamples: [],
        lateChecks: 0,
        lateHits: 0,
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
    const cutoff = Math.max(1, Math.ceil(sorted.length * 0.6));
    const sub = sorted.slice(0, cutoff);
    const mid = Math.floor(sub.length / 2);
    return sub.length % 2 === 1 ? sub[mid] : (sub[mid - 1] + sub[mid]) / 2;
  }

  function recordTimingObservation(roomId, oldNum, newNum, nowMs, tlInfo) {
    const sess = ensureRoomSessionStats(roomId, oldNum, nowMs);

    if (oldNum === null || newNum === null || sess.lastChangeTs === null) {
      sess.lastNum = newNum;
      sess.lastChangeTs = nowMs;
      sess.lastWasLateReturn = Boolean(tlInfo && tlInfo.isLateReturn);
      return;
    }

    const deltaSec = (nowMs - sess.lastChangeTs) / 1000;
    const prevWasLate = sess.lastWasLateReturn;
    const currIsLate = Boolean(tlInfo && tlInfo.isLateReturn);
    const prevWasQuickSkip = Boolean(tlInfo && tlInfo.prevWasQuickSkip);
    const advancedNormalBy = tlInfo ? tlInfo.advancedNormalBy : newNum - oldNum;

    sess.lastNum = newNum;
    sess.lastChangeTs = nowMs;
    sess.lastWasLateReturn = currIsLate;

    // 若是瞬間跳過（<= 15 秒無人到場）或超過 45 分鐘休診，不拿來拉低/拉高正常單人看診時間
    if (prevWasQuickSkip || deltaSec < MIN_VALID_CONSULT_SEC || deltaSec > MAX_VALID_STEP_SEC) {
      return;
    }

    const hist = historyStats[roomId] || {
      normalSec: null,
      effectiveSecPerNum: null,
      lateInsertProb: DEFAULT_LATE_SLOT_PROB,
      totalSamples: 0,
      recentBaseSamples: [],
      updatedAt: null
    };

    // 情況 A：螢幕明確顯示過號回診
    if (prevWasLate || currIsLate) {
      const singlePatientSec = deltaSec;
      const alphaSess = 0.4;
      sess.samples.push(singlePatientSec);
      sess.normalSamples.push(singlePatientSec);
      if (sess.samples.length > 30) sess.samples.shift();
      if (sess.normalSamples.length > 30) sess.normalSamples.shift();

      sess.ewmaNormalSec =
        sess.ewmaNormalSec === null
          ? singlePatientSec
          : alphaSess * singlePatientSec + (1 - alphaSess) * sess.ewmaNormalSec;
      sess.ewmaEffectiveSec =
        sess.ewmaEffectiveSec === null
          ? singlePatientSec
          : alphaSess * singlePatientSec + (1 - alphaSess) * sess.ewmaEffectiveSec;

      if (currIsLate) {
        sess.lateChecks += 1;
        sess.lateHits += 1;
        const rawSlotProb = clamp((sess.lateHits / sess.lateChecks) * 2, 0.05, 1.0);
        sess.sessionLateProb =
          sess.sessionLateProb === null
            ? rawSlotProb
            : 0.35 * rawSlotProb + 0.65 * sess.sessionLateProb;
        hist.lateInsertProb = clamp(
          0.2 * 1.0 + 0.8 * (hist.lateInsertProb ?? DEFAULT_LATE_SLOT_PROB),
          0.05,
          0.95
        );
      }

      const alphaHist = hist.totalSamples < 8 ? 0.3 : 0.15;
      hist.normalSec =
        hist.normalSec === null
          ? singlePatientSec
          : alphaHist * singlePatientSec + (1 - alphaHist) * hist.normalSec;
      hist.effectiveSecPerNum =
        hist.effectiveSecPerNum === null
          ? singlePatientSec
          : alphaHist * singlePatientSec + (1 - alphaHist) * hist.effectiveSecPerNum;
      hist.recentBaseSamples = [...(hist.recentBaseSamples || []), singlePatientSec].slice(-25);
      hist.totalSamples = (hist.totalSamples || 0) + 1;
      hist.updatedAt = nowMs;
      historyStats[roomId] = hist;
      saveHistoryStats();
      return;
    }

    // 情況 B：一般正常號正向推進
    const deltaNum = advancedNormalBy;
    if (deltaNum <= 0 || deltaNum > MAX_VALID_JUMP) return;

    const secPerNum = deltaSec / deltaNum;
    const refPool = [...(hist.recentBaseSamples || []), ...sess.normalSamples];
    const baseRef =
      sess.ewmaNormalSec ||
      computeLowerMedian(refPool) ||
      hist.normalSec ||
      secPerNum;

    let inferredNormalSec = secPerNum;
    let isLikelyLateInsert = false;

    if (deltaNum === 1 && baseRef > 0 && (sess.samples.length >= 1 || hist.totalSamples >= 1)) {
      const ratio = deltaSec / baseRef;
      sess.lateChecks += 1;
      if (ratio >= LATE_INSERT_RATIO_MIN && ratio <= LATE_INSERT_RATIO_MAX) {
        isLikelyLateInsert = true;
        sess.lateHits += 1;
        inferredNormalSec = deltaSec / 2;
      }

      const rawSlotProb = clamp((sess.lateHits / sess.lateChecks) * 2, 0.05, 1.0);
      sess.sessionLateProb =
        sess.sessionLateProb === null
          ? rawSlotProb
          : 0.35 * rawSlotProb + 0.65 * sess.sessionLateProb;

      const histProbAlpha = hist.totalSamples < 10 ? 0.25 : 0.12;
      hist.lateInsertProb = clamp(
        histProbAlpha * (isLikelyLateInsert ? 1.0 : 0.0) * 2 +
          (1 - histProbAlpha) * (hist.lateInsertProb ?? DEFAULT_LATE_SLOT_PROB),
        0.05,
        0.95
      );
    }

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

    const alphaHist = hist.totalSamples < 8 ? 0.3 : 0.15;
    hist.effectiveSecPerNum =
      hist.effectiveSecPerNum === null
        ? secPerNum
        : alphaHist * secPerNum + (1 - alphaHist) * hist.effectiveSecPerNum;

    hist.normalSec =
      hist.normalSec === null
        ? inferredNormalSec
        : alphaHist * inferredNormalSec + (1 - alphaHist) * hist.normalSec;

    hist.recentBaseSamples = [...(hist.recentBaseSamples || []), inferredNormalSec].slice(-25);
    hist.totalSamples = (hist.totalSamples || 0) + 1;
    hist.updatedAt = nowMs;

    historyStats[roomId] = hist;
    saveHistoryStats();
  }

  function getRoomPaceSummary(roomId) {
    const sess = sessionStats[roomId];
    const hist = historyStats[roomId];
    const sessCount = sess ? sess.samples.length : 0;
    const histCount = hist ? hist.totalSamples || 0 : 0;

    if (sessCount === 0 && histCount === 0) {
      return { ready: false, sessCount: 0, histCount: 0 };
    }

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

    const histLateProb =
      hist && typeof hist.lateInsertProb === 'number'
        ? hist.lateInsertProb
        : DEFAULT_LATE_SLOT_PROB;
    let lateSlotProb = histLateProb;
    if (sess && sess.sessionLateProb !== null) {
      const wSess = Math.min(sess.lateChecks, 8);
      const wHist = Math.min(histCount, 4);
      lateSlotProb = (wHist * histLateProb + wSess * sess.sessionLateProb) / (wHist + wSess);
    }
    lateSlotProb = clamp(lateSlotProb, 0.05, 0.95);

    // 考量每兩號插 1 位過號的綜合平均每號時間
    const avgSecPerNum = normalSec * (1 + lateSlotProb * 0.5);

    return {
      ready: true,
      source: sessCount > 0 ? (histCount > sessCount ? 'blended' : 'session') : 'history',
      sessCount,
      histCount,
      normalSec,
      avgSecPerNum,
      avgMinPerNum: avgSecPerNum / 60,
      lateSlotProb,
      lateSlotProbPct: Math.round(lateSlotProb * 100)
    };
  }

  function predictWaitTime(roomId, remainingNums) {
    if (remainingNums <= 0) return null;
    const pace = getRoomPaceSummary(roomId);
    if (!pace.ready) return pace;

    const possibleLateSlots = Math.floor(remainingNums / 2);
    const expectedLatePatients = possibleLateSlots * pace.lateSlotProb;

    const minSec = remainingNums * pace.normalSec;
    const expectedSec = (remainingNums + expectedLatePatients) * pace.normalSec;
    const maxSec = (remainingNums + possibleLateSlots) * pace.normalSec;
    const nowMs = Date.now();

    return {
      ...pace,
      minSec,
      expectedSec,
      maxSec,
      expectedMin: Math.max(1, Math.round(expectedSec / 60)),
      minMin: Math.max(1, Math.round(minSec / 60)),
      maxMin: Math.max(1, Math.round(maxSec / 60)),
      etaTs: nowMs + expectedSec * 1000,
      minTs: nowMs + minSec * 1000,
      maxTs: nowMs + maxSec * 1000,
      etaTimeStr: formatTimeHM(nowMs + expectedSec * 1000),
      effectiveMinPerNum: expectedSec / remainingNums / 60
    };
  }

  function formatTimeHM(timestampMs) {
    const d = new Date(timestampMs);
    return `${String(d.getHours()).padStart(2, '0')}:${String(d.getMinutes()).padStart(2, '0')}`;
  }

  function formatTimeHMS(timestampMs) {
    const d = new Date(timestampMs);
    return `${String(d.getHours()).padStart(2, '0')}:${String(d.getMinutes()).padStart(2, '0')}:${String(d.getSeconds()).padStart(2, '0')}`;
  }

  function formatDurationShort(sec) {
    if (sec === null || sec === undefined || !Number.isFinite(sec)) return '';
    if (sec < 60) return `${Math.round(sec)}秒`;
    const mins = sec / 60;
    return mins < 10 ? `${mins.toFixed(1)}分` : `${Math.round(mins)}分`;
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
    if (!rawLabel) return `第${numberToChinese(fallbackIndex + 1)}診`;
    const name = rawLabel
      .replace(/[（(][^）)]*[）)]/g, '')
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

      ensureRoomSessionStats(id, num, nowMs);
      ensureRoomTimeline(id, num, nowMs);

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

    if (!config.chartRoomId || !rooms.some((r) => r.id === config.chartRoomId)) {
      const preferred = rooms.find((r) => config.rooms[r.id]?.selected) || rooms[0];
      config.chartRoomId = preferred ? preferred.id : '';
    }

    return rooms;
  }

  // ---------- Change Detection & Announcement Logic ----------
  function getLeadCount() {
    const parsed = parseInt(config.leadCount, 10);
    return Number.isFinite(parsed) ? Math.max(0, parsed) : 6;
  }

  function evaluateRoomChange(room, newNum) {
    const roomCfg = config.rooms[room.id];
    // 嚴格僅在「已勾選該診間」且「已開啟語音監控」時才播報
    if (!roomCfg || !roomCfg.selected) return;
    if (!monitoringActive) return;

    const myNum = parseCallNumber(roomCfg.myNumber);
    const leadCount = getLeadCount();
    const spokenNum = numberToChinese(newNum);

    let speechMsg = '';
    let logMsg = '';
    let level = 'info';

    if (myNum !== null) {
      const diff = myNum - newNum;
      if (diff >= 0 && diff <= leadCount) {
        speechMsg = `${room.speechName}，${spokenNum}號，請到診所報到`;
        logMsg = `${room.speechName} ${newNum}號，請到診所報到`;
        level = diff === 0 ? 'urgent' : 'alert';
      } else if (diff < 0 && diff >= -2) {
        if (config.mode === 'all' || diff === -1) {
          speechMsg = `${room.speechName}，${spokenNum}號，已過號`;
          logMsg = `${room.speechName} ${newNum}號，已過號`;
          level = 'warn';
        }
      } else if (config.mode === 'all') {
        speechMsg = `${room.speechName}，${spokenNum}號`;
        logMsg = `${room.speechName} ${newNum}號`;
      }
    } else if (config.mode === 'all') {
      speechMsg = `${room.speechName}，${spokenNum}號`;
      logMsg = `${room.speechName} ${newNum}號`;
    }

    if (speechMsg) {
      speakText(speechMsg);
      addLog(logMsg, level);
    }
  }

  function checkAllRooms(source = 'poll') {
    if (discoveredRooms.some((r) => !document.body.contains(r.el))) {
      discoverRooms();
      attachObservers();
      renderRoomList();
      renderChartTabs();
    }

    applyDomAudioMute();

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
          // 無論是否開啟語音，皆背景記錄各診間真實速度與時間軸，持續完善預測模型
          const tlInfo = recordTimelineEvent(room.id, newNum, nowMs);
          recordTimingObservation(room.id, oldNum, newNum, nowMs, tlInfo);
          evaluateRoomChange(room, newNum);
        }
      }
    }

    if (anyChanged || source === 'init') {
      updateRoomBadges();
    }
    renderTimelineChart();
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

  // ---------- Tooltip Helpers for Timeline Chart ----------
  function ensureTooltipEl() {
    let tip = document.getElementById('mpvr-chart-tooltip');
    if (!tip) {
      tip = document.createElement('div');
      tip.id = 'mpvr-chart-tooltip';
      document.body.appendChild(tip);
    }
    return tip;
  }

  function bindSvgTooltips(svg) {
    const tip = ensureTooltipEl();
    svg.querySelectorAll('[data-tip]').forEach((node) => {
      node.addEventListener('mouseenter', (e) => {
        tip.innerHTML = node.getAttribute('data-tip');
        tip.style.display = 'block';
        positionTooltip(tip, e);
      });
      node.addEventListener('mousemove', (e) => {
        positionTooltip(tip, e);
      });
      node.addEventListener('mouseleave', () => {
        tip.style.display = 'none';
      });
    });
  }

  function positionTooltip(tip, e) {
    const pad = 12;
    let x = e.clientX + pad;
    let y = e.clientY + pad;
    const rect = tip.getBoundingClientRect();
    if (x + rect.width > window.innerWidth - 8) {
      x = Math.max(8, e.clientX - rect.width - pad);
    }
    if (y + rect.height > window.innerHeight - 8) {
      y = Math.max(8, e.clientY - rect.height - pad);
    }
    tip.style.left = `${x}px`;
    tip.style.top = `${y}px`;
  }

  // ---------- Left Timeline Visualization Chart ----------
  function createChartPanel() {
    if (document.getElementById('mpvr-chart-root')) return;

    const root = document.createElement('div');
    root.id = 'mpvr-chart-root';
    root.innerHTML = `
      <div class="mpvr-chart-card ${config.chartCollapsed ? 'collapsed' : ''}" id="mpvr-chart-card">
        <div class="mpvr-chart-header">
          <div class="mpvr-chart-title">
            <span>📈 看診時間軸與預測</span>
          </div>
          <div class="mpvr-chart-controls">
            <button type="button" class="mpvr-chart-btn mpvr-follow-btn" id="mpvr-follow-btn" style="display:none;" title="捲動回最新進度並恢復自動追蹤">
              ⏭ 最新
            </button>
            <button type="button" class="mpvr-chart-btn" id="mpvr-orient-btn" title="切換時間橫軸 / 時間縱軸">
              ${config.chartOrientation === 'horizontal' ? '↔ 橫式' : '↕ 直式'}
            </button>
            <button type="button" class="mpvr-chart-btn" id="mpvr-chart-collapse-btn">
              ${config.chartCollapsed ? '展開' : '收合'}
            </button>
          </div>
        </div>

        <div class="mpvr-chart-body">
          <div class="mpvr-chart-tabs" id="mpvr-chart-tabs"></div>

          <div class="mpvr-late-bar" id="mpvr-late-bar">
            <span class="mpvr-late-title">過號列表：</span>
            <div class="mpvr-late-chips" id="mpvr-late-chips">
              <span class="mpvr-late-empty">目前無跳過號碼</span>
            </div>
          </div>

          <div class="mpvr-chart-summary" id="mpvr-chart-summary"></div>

          <div class="mpvr-chart-canvas-wrap ${config.chartOrientation === 'horizontal' ? 'mode-horizontal' : 'mode-vertical'}" id="mpvr-chart-canvas-wrap">
            <svg id="mpvr-chart-svg" class="mpvr-chart-svg"></svg>
          </div>

          <div class="mpvr-chart-legend">
            <span><i class="mpvr-lg-dot normal"></i>一般看診</span>
            <span><i class="mpvr-lg-dot skip"></i>瞬間過號</span>
            <span><i class="mpvr-lg-dot late"></i>過號回診</span>
            <span><i class="mpvr-lg-dot active"></i>進行中</span>
            <span><i class="mpvr-lg-dot target"></i>預估到號</span>
          </div>
        </div>
      </div>
    `;

    document.body.appendChild(root);

    const wrap = document.getElementById('mpvr-chart-canvas-wrap');
    const card = document.getElementById('mpvr-chart-card');
    const followBtn = document.getElementById('mpvr-follow-btn');

    const updateFollowBtnUI = () => {
      if (followBtn) {
        followBtn.style.display = chartAutoFollow ? 'none' : 'inline-block';
      }
    };

    const syncAutoFollowFromScroll = () => {
      if (config.chartOrientation === 'horizontal') {
        const maxScroll = Math.max(0, wrap.scrollWidth - wrap.clientWidth);
        chartAutoFollow = maxScroll <= 4 || maxScroll - wrap.scrollLeft <= 32;
      } else {
        const maxScroll = Math.max(0, wrap.scrollHeight - wrap.clientHeight);
        chartAutoFollow = maxScroll <= 4 || maxScroll - wrap.scrollTop <= 32;
      }
      updateFollowBtnUI();
    };

    // 游標在圖表區時，攔截滾輪避免捲動到背景原網頁，並依目前方向一致移動時間軸
    // 方向一致：滾輪往下 (delta > 0) 一律往較新／未來移動；滾輪往上 (delta < 0) 一律往過去移動
    wrap.addEventListener(
      'wheel',
      (e) => {
        e.preventDefault();
        e.stopPropagation();
        const delta = Math.abs(e.deltaY) >= Math.abs(e.deltaX) ? e.deltaY : e.deltaX;
        if (config.chartOrientation === 'horizontal') {
          wrap.scrollLeft += delta;
        } else {
          wrap.scrollTop += delta;
        }
        syncAutoFollowFromScroll();
      },
      { passive: false }
    );

    // 游標在圖表卡片的其他區域（標題列、過號列等）也阻止滾輪穿透到背景原網頁
    card.addEventListener(
      'wheel',
      (e) => {
        if (!wrap.contains(e.target)) {
          e.preventDefault();
          e.stopPropagation();
        }
      },
      { passive: false }
    );

    wrap.addEventListener('scroll', () => {
      syncAutoFollowFromScroll();
    });

    followBtn.addEventListener('click', () => {
      chartAutoFollow = true;
      updateFollowBtnUI();
      scrollChartToLatest();
    });

    document.getElementById('mpvr-orient-btn').addEventListener('click', () => {
      config.chartOrientation =
        config.chartOrientation === 'horizontal' ? 'vertical' : 'horizontal';
      document.getElementById('mpvr-orient-btn').textContent =
        config.chartOrientation === 'horizontal' ? '↔ 橫式' : '↕ 直式';
      wrap.classList.toggle('mode-horizontal', config.chartOrientation === 'horizontal');
      wrap.classList.toggle('mode-vertical', config.chartOrientation === 'vertical');
      chartAutoFollow = true;
      updateFollowBtnUI();
      saveConfig();
      renderTimelineChart();
    });

    document.getElementById('mpvr-chart-collapse-btn').addEventListener('click', () => {
      config.chartCollapsed = !config.chartCollapsed;
      card.classList.toggle('collapsed', config.chartCollapsed);
      document.getElementById('mpvr-chart-collapse-btn').textContent = config.chartCollapsed
        ? '展開'
        : '收合';
      saveConfig();
      if (!config.chartCollapsed) {
        chartAutoFollow = true;
        updateFollowBtnUI();
        renderTimelineChart();
      }
    });

    window.addEventListener('resize', () => {
      if (!config.chartCollapsed) renderTimelineChart();
    });

    renderChartTabs();
    renderTimelineChart();
  }

  function scrollChartToLatest() {
    const wrap = document.getElementById('mpvr-chart-canvas-wrap');
    if (!wrap) return;
    if (config.chartOrientation === 'horizontal') {
      wrap.scrollLeft = Math.max(0, wrap.scrollWidth - wrap.clientWidth);
      wrap.scrollTop = 0;
    } else {
      wrap.scrollTop = Math.max(0, wrap.scrollHeight - wrap.clientHeight);
      wrap.scrollLeft = 0;
    }
  }

  function renderChartTabs() {
    const tabsEl = document.getElementById('mpvr-chart-tabs');
    if (!tabsEl) return;
    tabsEl.innerHTML = '';

    for (const room of discoveredRooms) {
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = `mpvr-chart-tab ${room.id === config.chartRoomId ? 'active' : ''}`;
      btn.textContent = `${room.speechName} (${room.lastRaw || '--'})`;
      btn.addEventListener('click', () => {
        config.chartRoomId = room.id;
        chartAutoFollow = true;
        const followBtn = document.getElementById('mpvr-follow-btn');
        if (followBtn) followBtn.style.display = 'none';
        saveConfig();
        renderChartTabs();
        renderTimelineChart();
      });
      tabsEl.appendChild(btn);
    }
  }

  function renderTimelineChart() {
    if (config.chartCollapsed) return;
    const svg = document.getElementById('mpvr-chart-svg');
    const wrap = document.getElementById('mpvr-chart-canvas-wrap');
    const lateChips = document.getElementById('mpvr-late-chips');
    const summaryEl = document.getElementById('mpvr-chart-summary');
    if (!svg || !wrap) return;

    const room =
      discoveredRooms.find((r) => r.id === config.chartRoomId) || discoveredRooms[0];
    if (!room) {
      svg.innerHTML = '';
      return;
    }

    const tabs = document.querySelectorAll('.mpvr-chart-tab');
    discoveredRooms.forEach((r, idx) => {
      if (tabs[idx]) {
        tabs[idx].textContent = `${r.speechName} (${r.lastRaw || '--'})`;
      }
    });

    const tl = timelineStore[room.id] || { highWaterMark: room.lastNum, lateList: [], events: [] };
    const roomCfg = config.rooms[room.id] || {};
    const myNum = parseCallNumber(roomCfg.myNumber);
    const leadCount = getLeadCount();
    const nowMs = Date.now();

    // 1. 渲染上方過號列表
    if (lateChips) {
      if (tl.lateList && tl.lateList.length > 0) {
        lateChips.innerHTML = tl.lateList
          .map((n) => `<span class="mpvr-late-chip">#${n}</span>`)
          .join('');
      } else {
        lateChips.innerHTML = `<span class="mpvr-late-empty">目前無跳過號碼</span>`;
      }
    }

    // 2. 計算均速與預測摘要（永遠顯示平均每號看診時間）
    const pace = getRoomPaceSummary(room.id);
    const baseNum = tl.highWaterMark !== null ? tl.highWaterMark : room.lastNum;
    const rem = myNum !== null && baseNum !== null && myNum > baseNum ? myNum - baseNum : 0;
    const pred = rem > 0 ? predictWaitTime(room.id, rem) : null;

    if (summaryEl) {
      const avgText = pace.ready
        ? `平均 <strong>${pace.avgMinPerNum.toFixed(1)} 分/號</strong>（單人 ${formatDurationShort(pace.normalSec)}｜本次 ${pace.sessCount} / 歷史 ${pace.histCount} 筆）`
        : `平均看診時間：<strong>累計跳號中</strong>（尚未有有效樣本）`;

      let targetText = '';
      if (myNum !== null && baseNum !== null) {
        if (rem > 0 && pred && pred.ready) {
          targetText = `<div>目標 <strong>#${myNum}</strong>（差 ${rem} 號）｜預估 <strong>${pred.etaTimeStr}</strong>（約 ${pred.expectedMin} 分，區間 ${pred.minMin}~${pred.maxMin} 分）</div>`;
        } else if (rem > 0) {
          targetText = `<div>目標 <strong>#${myNum}</strong>（差 ${rem} 號）｜等待下一次有效跳號即可推估時間</div>`;
        } else if (myNum === baseNum) {
          targetText = `<div>目標 <strong>#${myNum}</strong>｜<span style="color:#dc2626;font-weight:700;">已到號，請到診所報到！</span></div>`;
        } else {
          targetText = `<div>目標 <strong>#${myNum}</strong>｜目前進度 #${baseNum}（已過號）</div>`;
        }
      }

      summaryEl.innerHTML = `<div>⏱ ${avgText}</div>${targetText}`;
    }

    const events = tl.events || [];
    if (!events.length) {
      svg.setAttribute('viewBox', '0 0 300 120');
      svg.setAttribute('width', '100%');
      svg.setAttribute('height', '120');
      svg.innerHTML = `<text x="150" y="65" text-anchor="middle" fill="#6b7280" font-size="13">尚未偵測到有效看診號碼</text>`;
      return;
    }

    // 保留捲動位置（若使用者手動往回看舊紀錄則不強行跳回最新）
    const prevScrollLeft = wrap.scrollLeft;
    const prevScrollTop = wrap.scrollTop;

    const wrapW = Math.max(220, wrap.clientWidth);
    const wrapH = Math.max(180, wrap.clientHeight);
    const hasActiveTarget = Boolean(myNum !== null && baseNum !== null && myNum > baseNum);

    if (config.chartOrientation === 'horizontal') {
      renderHorizontalSvg(svg, wrapW, wrapH, events, nowMs, myNum, leadCount, pred, hasActiveTarget);
    } else {
      renderVerticalSvg(svg, wrapW, wrapH, events, nowMs, myNum, leadCount, pred, hasActiveTarget);
    }

    bindSvgTooltips(svg);

    if (chartAutoFollow) {
      scrollChartToLatest();
    } else {
      wrap.scrollLeft = prevScrollLeft;
      wrap.scrollTop = prevScrollTop;
    }
  }

  function buildTimelineScale({ visibleSpan, padStart, padEnd, firstTs, nowMs, eventCount, pred, hasActiveTarget, pxPerEvent }) {
    const usableVisible = Math.max(150, visibleSpan - padStart - padEnd);
    const hasFuture = Boolean(hasActiveTarget && pred && pred.ready && pred.maxTs > nowMs);

    const rawHistMs = Math.max(60 * 1000, nowMs - firstTs);
    const histPadStartMs = Math.max(15 * 1000, rawHistMs * 0.06);
    const domainStart = firstTs - histPadStartMs;
    const histSpanMs = Math.max(60 * 1000, nowMs - domainStart);

    // 未來預測區最多佔可視範圍的 38%，確保最新實際進度與整個綠色預測區間同時可見
    const maxFutureBudget = hasFuture ? Math.min(Math.floor(usableVisible * 0.38), 220) : 0;
    const minFuturePx = hasFuture ? Math.min(110, maxFutureBudget) : 0;

    const minHistPx = Math.max(110, usableVisible - (hasFuture ? maxFutureBudget : 0));
    const desiredHistPx = Math.max(minHistPx, eventCount * pxPerEvent);
    const histPxPerMs = desiredHistPx / histSpanMs;

    let futurePx = 0;
    let futureCompressed = false;
    let futureSpanMs = 0;

    if (hasFuture) {
      futureSpanMs = Math.max(1000, pred.maxTs - nowMs);
      const linearFuturePx = futureSpanMs * histPxPerMs;
      if (linearFuturePx > maxFutureBudget) {
        futurePx = maxFutureBudget;
        futureCompressed = true;
      } else {
        futurePx = Math.max(minFuturePx, linearFuturePx);
      }
    }

    const nowPos = padStart + desiredHistPx;
    const totalCanvasSpan = Math.max(visibleSpan, Math.round(padStart + desiredHistPx + futurePx + padEnd));

    const posOf = (ts) => {
      if (ts <= nowMs || !hasFuture) {
        return padStart + ((ts - domainStart) / histSpanMs) * desiredHistPx;
      }
      const frac = clamp((ts - nowMs) / futureSpanMs, 0, 1);
      return nowPos + frac * futurePx;
    };

    return {
      domainStart,
      histSpanMs,
      desiredHistPx,
      nowPos,
      futurePx,
      futureCompressed,
      hasFuture,
      totalCanvasSpan,
      posOf
    };
  }

  function buildEventTooltip(ev, isLast, nextEv, nowMs) {
    const typeLabel = ev.isLateReturn
      ? '過號回診'
      : ev.isQuickSkip
        ? '瞬間跳過（列為過號）'
        : isLast
          ? '目前看診中'
          : '一般看診';
    const durSec = nextEv
      ? ev.durationSec ?? (nextEv.ts - ev.ts) / 1000
      : (nowMs - ev.ts) / 1000;
    const durLabel = isLast
      ? `已進行：${formatDurationShort(durSec)}`
      : `看診耗時：${formatDurationShort(durSec)}`;
    return escapeHtmlAttr(
      `<strong>#${ev.num}</strong>（${typeLabel}）<br/>叫號時間：${formatTimeHMS(ev.ts)}<br/>${durLabel}`
    );
  }

  function renderHorizontalSvg(svg, w, h, events, nowMs, myNum, leadCount, pred, hasActiveTarget) {
    const padL = 32;
    const padR = 44;
    const padT = 80;
    const padB = 42;

    const scale = buildTimelineScale({
      visibleSpan: w,
      padStart: padL,
      padEnd: padR,
      firstTs: events[0].ts,
      nowMs,
      eventCount: events.length,
      pred,
      hasActiveTarget,
      pxPerEvent: 54
    });

    const chartW = scale.totalCanvasSpan;
    // 嚴格貼合容器高度，橫式絕不產生縱向捲軸
    const chartH = Math.max(180, h);
    const axisY = Math.round(padT + Math.max(24, (chartH - padT - padB) * 0.52));

    const xOf = scale.posOf;
    const nowX = scale.nowPos;
    const parts = [];

    // 歷史區背景時間刻度（線性段）
    const histTickCount = Math.max(3, Math.min(8, Math.floor(scale.desiredHistPx / 88)));
    for (let i = 0; i <= histTickCount; i++) {
      const t = scale.domainStart + (scale.histSpanMs * i) / histTickCount;
      const x = xOf(t);
      parts.push(
        `<line x1="${x}" y1="22" x2="${x}" y2="${chartH - padB + 4}" stroke="#e5e7eb" stroke-dasharray="2,3" />`
      );
      parts.push(
        `<text x="${x}" y="${chartH - padB + 20}" text-anchor="middle" fill="#6b7280" font-size="11">${formatTimeHM(t)}</text>`
      );
    }

    // 主時間軸基線
    parts.push(
      `<line x1="${padL}" y1="${axisY}" x2="${chartW - padR + 12}" y2="${axisY}" stroke="#cbd5e1" stroke-width="2" />`
    );

    // 未來預測區間與動態縮尺標示
    if (scale.hasFuture && myNum !== null) {
      const minX = xOf(pred.minTs);
      const maxX = xOf(pred.maxTs);
      const etaX = xOf(pred.etaTs);

      // 樂觀～保守綠色區間帶
      parts.push(
        `<rect x="${minX}" y="${axisY - 14}" width="${Math.max(8, maxX - minX)}" height="28" rx="6" fill="rgba(16, 185, 129, 0.16)" stroke="rgba(16, 185, 129, 0.45)" stroke-dasharray="3,2" />`
      );
      parts.push(
        `<line x1="${nowX}" y1="${axisY}" x2="${etaX}" y2="${axisY}" stroke="#10b981" stroke-width="2" stroke-dasharray="5,4" />`
      );

      // 若未來段經過壓縮，在「現在」與綠色區間之間畫折斷縮尺標記
      if (scale.futureCompressed && minX - nowX >= 22) {
        const bx = nowX + Math.min(26, (minX - nowX) * 0.45);
        parts.push(
          `<path d="M ${bx - 5} ${axisY + 6} L ${bx - 1} ${axisY - 6} M ${bx + 1} ${axisY + 6} L ${bx + 5} ${axisY - 6}" stroke="#059669" stroke-width="1.6" fill="none" />`
        );
        parts.push(
          `<text x="${bx}" y="${axisY + 18}" text-anchor="middle" fill="#059669" font-size="9.5">縮尺</text>`
        );
      }

      const lastHigh = events.reduce((m, e) => (e.isLateReturn ? m : Math.max(m, e.num)), events[0].num);
      const alertNum = myNum - leadCount;
      if (leadCount > 0 && alertNum > lastHigh) {
        const ratio = (alertNum - lastHigh) / (myNum - lastHigh);
        const alertTs = nowMs + pred.expectedSec * ratio * 1000;
        const alertX = xOf(alertTs);
        const alertTip = escapeHtmlAttr(
          `<strong>🔔 報到提醒點 #${alertNum}</strong><br/>預估時間：${formatTimeHM(alertTs)}`
        );
        parts.push(
          `<g class="mpvr-marker" data-tip="${alertTip}"><circle cx="${alertX}" cy="${axisY}" r="5" fill="#f59e0b" stroke="#ffffff" stroke-width="1.5" /><text x="${alertX}" y="${axisY + 29}" text-anchor="middle" fill="#b45309" font-size="10" font-weight="600">報到#${alertNum}</text></g>`
        );
      }

      const etaTip = escapeHtmlAttr(
        `<strong>🎯 我的號碼 #${myNum}</strong><br/>預估到號：${pred.etaTimeStr}（約 ${pred.expectedMin} 分）<br/>綠色區間：${formatTimeHM(pred.minTs)} ~ ${formatTimeHM(pred.maxTs)}（${pred.minMin}~${pred.maxMin} 分）`
      );
      parts.push(
        `<g class="mpvr-marker" data-tip="${etaTip}"><circle cx="${etaX}" cy="${axisY}" r="7" fill="#10b981" stroke="#ffffff" stroke-width="2" /><text x="${etaX}" y="${axisY - 22}" text-anchor="middle" fill="#047857" font-size="12" font-weight="700">🎯 #${myNum}</text><text x="${etaX}" y="${axisY - 9}" text-anchor="middle" fill="#059669" font-size="10.5">約 ${pred.etaTimeStr}</text></g>`
      );
      parts.push(
        `<text x="${etaX}" y="${chartH - padB + 20}" text-anchor="middle" fill="#059669" font-size="10.5" font-weight="600">${pred.etaTimeStr}</text>`
      );
    }

    // 號碼間淡淡的看診時間連線
    for (let i = 0; i < events.length; i++) {
      const ev = events[i];
      const nextEv = events[i + 1];
      const x1 = xOf(ev.ts);
      const x2 = nextEv ? xOf(nextEv.ts) : nowX;
      const durSec = nextEv
        ? ev.durationSec ?? (nextEv.ts - ev.ts) / 1000
        : (nowMs - ev.ts) / 1000;

      const lineColor = ev.isQuickSkip
        ? 'rgba(148, 163, 184, 0.4)'
        : ev.isLateReturn
          ? 'rgba(245, 158, 11, 0.42)'
          : 'rgba(37, 99, 235, 0.32)';
      parts.push(
        `<line x1="${x1}" y1="${axisY}" x2="${x2}" y2="${axisY}" stroke="${lineColor}" stroke-width="5" stroke-linecap="round" />`
      );

      if (x2 - x1 >= 36 && durSec >= 1) {
        const midX = (x1 + x2) / 2;
        parts.push(
          `<text x="${midX}" y="${axisY + 18}" text-anchor="middle" fill="#64748b" font-size="10">${formatDurationShort(durSec)}</text>`
        );
      }
    }

    // 防重疊多層標籤配置
    const tierOffsets = [15, 31, 47, 63];
    const tierLastRightX = tierOffsets.map(() => -Infinity);

    events.forEach((ev, idx) => {
      const x = xOf(ev.ts);
      const isLast = idx === events.length - 1;
      const nextEv = events[idx + 1];
      const color = isLast
        ? '#ef4444'
        : ev.isQuickSkip
          ? '#94a3b8'
          : ev.isLateReturn
            ? '#f59e0b'
            : '#2563eb';

      const numLabel = ev.isLateReturn
        ? `#${ev.num}過`
        : ev.isQuickSkip
          ? `#${ev.num}跳`
          : `#${ev.num}`;
      const halfW = numLabel.length * 4.4 + 4;

      let chosenTier = 0;
      let found = false;
      for (let t = 0; t < tierOffsets.length; t++) {
        if (x - halfW > tierLastRightX[t] + 6) {
          chosenTier = t;
          found = true;
          break;
        }
      }
      if (!found) {
        chosenTier = tierLastRightX.indexOf(Math.min(...tierLastRightX));
      }
      tierLastRightX[chosenTier] = x + halfW;

      const labelY = axisY - tierOffsets[chosenTier];
      const tipHtml = buildEventTooltip(ev, isLast, nextEv, nowMs);

      const group = [];
      if (chosenTier > 0) {
        group.push(
          `<line x1="${x}" y1="${axisY - 6}" x2="${x}" y2="${labelY + 3}" stroke="rgba(148, 163, 184, 0.55)" stroke-width="1" stroke-dasharray="2,2" />`
        );
      }
      if (isLast) {
        group.push(`<circle cx="${x}" cy="${axisY}" r="11" fill="rgba(239, 68, 68, 0.18)" />`);
      }
      if (ev.isLateReturn) {
        group.push(
          `<polygon points="${x},${axisY - 7} ${x + 7},${axisY} ${x},${axisY + 7} ${x - 7},${axisY}" fill="${color}" stroke="#ffffff" stroke-width="1.5" />`
        );
      } else {
        group.push(
          `<circle cx="${x}" cy="${axisY}" r="${isLast ? 6.5 : 5.5}" fill="${color}" stroke="#ffffff" stroke-width="1.5" />`
        );
      }
      group.push(
        `<text x="${x}" y="${labelY}" text-anchor="middle" fill="${color}" font-size="11.5" font-weight="700">${numLabel}</text>`
      );

      parts.push(`<g class="mpvr-marker" data-tip="${tipHtml}">${group.join('')}</g>`);
    });

    // 現在時間垂直指示線
    parts.push(
      `<line x1="${nowX}" y1="22" x2="${nowX}" y2="${chartH - padB}" stroke="rgba(239, 68, 68, 0.45)" stroke-dasharray="3,3" />`
    );
    parts.push(
      `<text x="${nowX}" y="16" text-anchor="middle" fill="#dc2626" font-size="10">現在 ${formatTimeHM(nowMs)}</text>`
    );

    svg.setAttribute('width', String(chartW));
    svg.setAttribute('height', String(chartH));
    svg.setAttribute('viewBox', `0 0 ${chartW} ${chartH}`);
    svg.innerHTML = parts.join('');
  }

  function renderVerticalSvg(svg, w, h, events, nowMs, myNum, leadCount, pred, hasActiveTarget) {
    const padT = 26;
    const padB = 34;
    const axisX = 66;
    // 嚴格貼合容器寬度，直式絕不產生橫向捲軸
    const chartW = Math.max(220, w);

    const scale = buildTimelineScale({
      visibleSpan: h,
      padStart: padT,
      padEnd: padB,
      firstTs: events[0].ts,
      nowMs,
      eventCount: events.length,
      pred,
      hasActiveTarget,
      pxPerEvent: 34
    });

    const chartH = scale.totalCanvasSpan;
    const yOf = scale.posOf;
    const nowY = scale.nowPos;
    const parts = [];

    // 歷史區水平時間刻度網格
    const histTickCount = Math.max(3, Math.min(9, Math.floor(scale.desiredHistPx / 66)));
    for (let i = 0; i <= histTickCount; i++) {
      const t = scale.domainStart + (scale.histSpanMs * i) / histTickCount;
      const y = yOf(t);
      parts.push(
        `<line x1="${axisX - 8}" y1="${y}" x2="${chartW - 10}" y2="${y}" stroke="#e5e7eb" stroke-dasharray="2,3" />`
      );
      parts.push(
        `<text x="${axisX - 12}" y="${y + 4}" text-anchor="end" fill="#6b7280" font-size="11">${formatTimeHM(t)}</text>`
      );
    }

    // 主縱軸基線
    parts.push(
      `<line x1="${axisX}" y1="${padT}" x2="${axisX}" y2="${chartH - padB + 8}" stroke="#cbd5e1" stroke-width="2" />`
    );

    // 未來預測區間與動態縮尺標示
    let maxPredictedLabelY = nowY;
    if (scale.hasFuture && myNum !== null) {
      const minY = yOf(pred.minTs);
      const maxY = yOf(pred.maxTs);
      const etaY = yOf(pred.etaTs);
      maxPredictedLabelY = Math.max(maxY, etaY + 10);

      parts.push(
        `<rect x="${axisX - 14}" y="${minY}" width="28" height="${Math.max(8, maxY - minY)}" rx="6" fill="rgba(16, 185, 129, 0.16)" stroke="rgba(16, 185, 129, 0.45)" stroke-dasharray="3,2" />`
      );
      parts.push(
        `<line x1="${axisX}" y1="${nowY}" x2="${axisX}" y2="${etaY}" stroke="#10b981" stroke-width="2" stroke-dasharray="5,4" />`
      );

      if (scale.futureCompressed && minY - nowY >= 20) {
        const by = nowY + Math.min(22, (minY - nowY) * 0.45);
        parts.push(
          `<path d="M ${axisX - 6} ${by - 3} L ${axisX + 6} ${by - 1} M ${axisX - 6} ${by + 2} L ${axisX + 6} ${by + 4}" stroke="#059669" stroke-width="1.6" fill="none" />`
        );
        parts.push(
          `<text x="${axisX + 16}" y="${by + 3}" fill="#059669" font-size="9.5">縮尺</text>`
        );
      }

      const lastHigh = events.reduce((m, e) => (e.isLateReturn ? m : Math.max(m, e.num)), events[0].num);
      const alertNum = myNum - leadCount;
      if (leadCount > 0 && alertNum > lastHigh) {
        const ratio = (alertNum - lastHigh) / (myNum - lastHigh);
        const alertTs = nowMs + pred.expectedSec * ratio * 1000;
        const alertY = yOf(alertTs);
        const alertTip = escapeHtmlAttr(
          `<strong>🔔 報到提醒點 #${alertNum}</strong><br/>預估時間：${formatTimeHM(alertTs)}`
        );
        parts.push(
          `<g class="mpvr-marker" data-tip="${alertTip}"><circle cx="${axisX}" cy="${alertY}" r="5" fill="#f59e0b" stroke="#ffffff" stroke-width="1.5" /><text x="${axisX + 18}" y="${alertY + 4}" fill="#b45309" font-size="10.5" font-weight="600">🔔 報到#${alertNum} (${formatTimeHM(alertTs)})</text></g>`
        );
      }

      const etaTip = escapeHtmlAttr(
        `<strong>🎯 我的號碼 #${myNum}</strong><br/>預估到號：${pred.etaTimeStr}（約 ${pred.expectedMin} 分）<br/>綠色區間：${formatTimeHM(pred.minTs)} ~ ${formatTimeHM(pred.maxTs)}（${pred.minMin}~${pred.maxMin} 分）`
      );
      parts.push(
        `<g class="mpvr-marker" data-tip="${etaTip}"><circle cx="${axisX}" cy="${etaY}" r="7" fill="#10b981" stroke="#ffffff" stroke-width="2" /><text x="${axisX + 18}" y="${etaY + 4}" fill="#047857" font-size="11.5" font-weight="700">🎯 #${myNum} (約 ${pred.etaTimeStr})</text></g>`
      );
      parts.push(
        `<text x="${axisX - 12}" y="${etaY + 4}" text-anchor="end" fill="#059669" font-size="10.5" font-weight="600">${pred.etaTimeStr}</text>`
      );
    }

    // 號碼間淡淡的看診連線
    for (let i = 0; i < events.length; i++) {
      const ev = events[i];
      const nextEv = events[i + 1];
      const y1 = yOf(ev.ts);
      const y2 = nextEv ? yOf(nextEv.ts) : nowY;

      const lineColor = ev.isQuickSkip
        ? 'rgba(148, 163, 184, 0.4)'
        : ev.isLateReturn
          ? 'rgba(245, 158, 11, 0.42)'
          : 'rgba(37, 99, 235, 0.32)';
      parts.push(
        `<line x1="${axisX}" y1="${y1}" x2="${axisX}" y2="${y2}" stroke="${lineColor}" stroke-width="5" stroke-linecap="round" />`
      );
    }

    // 縱軸防重疊標籤排版
    let lastLabelY = -Infinity;
    const minRowHeight = 18;

    events.forEach((ev, idx) => {
      const y = yOf(ev.ts);
      const isLast = idx === events.length - 1;
      const nextEv = events[idx + 1];
      const durSec = nextEv
        ? ev.durationSec ?? (nextEv.ts - ev.ts) / 1000
        : (nowMs - ev.ts) / 1000;
      const color = isLast
        ? '#ef4444'
        : ev.isQuickSkip
          ? '#94a3b8'
          : ev.isLateReturn
            ? '#f59e0b'
            : '#2563eb';

      let labelY = y;
      if (labelY - lastLabelY < minRowHeight) {
        labelY = lastLabelY + minRowHeight;
      }
      lastLabelY = labelY;

      const tipHtml = buildEventTooltip(ev, isLast, nextEv, nowMs);
      const group = [];

      if (Math.abs(labelY - y) > 2) {
        group.push(
          `<line x1="${axisX + 6}" y1="${y}" x2="${axisX + 16}" y2="${labelY}" stroke="rgba(148, 163, 184, 0.55)" stroke-width="1" stroke-dasharray="2,2" />`
        );
      }

      if (isLast) {
        group.push(`<circle cx="${axisX}" cy="${y}" r="11" fill="rgba(239, 68, 68, 0.18)" />`);
      }

      if (ev.isLateReturn) {
        group.push(
          `<polygon points="${axisX},${y - 7} ${axisX + 7},${y} ${axisX},${y + 7} ${axisX - 7},${y}" fill="${color}" stroke="#ffffff" stroke-width="1.5" />`
        );
      } else {
        group.push(
          `<circle cx="${axisX}" cy="${y}" r="${isLast ? 6.5 : 5.5}" fill="${color}" stroke="#ffffff" stroke-width="1.5" />`
        );
      }

      const tag = ev.isLateReturn
        ? `#${ev.num}過`
        : ev.isQuickSkip
          ? `#${ev.num}跳`
          : `#${ev.num}`;
      const durText = durSec >= 1 ? ` · ${formatDurationShort(durSec)}` : '';
      group.push(
        `<text x="${axisX + 18}" y="${labelY + 4}" fill="${color}" font-size="11.5" font-weight="700">${tag} ${formatTimeHM(ev.ts)}${durText}</text>`
      );

      parts.push(`<g class="mpvr-marker" data-tip="${tipHtml}">${group.join('')}</g>`);
    });

    // 現在時間水平指示線
    parts.push(
      `<line x1="${axisX - 10}" y1="${nowY}" x2="${chartW - 10}" y2="${nowY}" stroke="rgba(239, 68, 68, 0.45)" stroke-dasharray="3,3" />`
    );
    parts.push(
      `<text x="${chartW - 12}" y="${nowY - 4}" text-anchor="end" fill="#dc2626" font-size="10">現在 ${formatTimeHM(nowMs)}</text>`
    );

    const finalH = Math.max(chartH, lastLabelY + 26, maxPredictedLabelY + 24);
    svg.setAttribute('width', String(chartW));
    svg.setAttribute('height', String(finalH));
    svg.setAttribute('viewBox', `0 0 ${chartW} ${finalH}`);
    svg.innerHTML = parts.join('');
  }

  // ---------- Right Control Panel UI ----------
  function injectStyles() {
    const css = `
      #mpvr-root, #mpvr-chart-root, #mpvr-chart-tooltip {
        font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", "Microsoft JhengHei", "Noto Sans TC", sans-serif;
        font-size: 13px;
        color: #1f2937;
        line-height: 1.45;
      }
      #mpvr-root *, #mpvr-chart-root * {
        box-sizing: border-box;
      }
      #mpvr-chart-tooltip {
        position: fixed;
        display: none;
        z-index: 1000001;
        pointer-events: none;
        background: rgba(15, 23, 42, 0.94);
        color: #f8fafc;
        padding: 6px 9px;
        border-radius: 7px;
        font-size: 11.5px;
        box-shadow: 0 6px 18px rgba(0, 0, 0, 0.25);
        white-space: nowrap;
      }
      .mpvr-marker {
        cursor: pointer;
      }

      /* Right Control Panel */
      #mpvr-root {
        position: fixed;
        right: 16px;
        bottom: 16px;
        z-index: 999999;
      }
      .mpvr-card {
        width: 350px;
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
      .mpvr-toggle-collapse, .mpvr-chart-btn {
        background: rgba(255, 255, 255, 0.16);
        border: none;
        color: #ffffff;
        border-radius: 6px;
        padding: 3px 8px;
        font-size: 12px;
        cursor: pointer;
      }
      .mpvr-toggle-collapse:hover, .mpvr-chart-btn:hover {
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

      /* Left Timeline Chart Panel */
      #mpvr-chart-root {
        position: fixed;
        left: 14px;
        top: 14px;
        bottom: 14px;
        z-index: 999998;
        pointer-events: none;
        display: flex;
        align-items: stretch;
      }
      .mpvr-chart-card {
        pointer-events: auto;
        width: clamp(290px, calc(50vw - 230px), 640px);
        max-width: calc(100vw - 28px);
        height: 100%;
        display: flex;
        flex-direction: column;
        background: rgba(255, 255, 255, 0.97);
        border: 1px solid #cbd5e1;
        border-radius: 12px;
        box-shadow: 0 10px 30px rgba(0, 0, 0, 0.15);
        overflow: hidden;
      }
      .mpvr-chart-card.collapsed {
        height: auto;
        width: auto;
        align-self: flex-start;
      }
      .mpvr-chart-card.collapsed .mpvr-chart-body {
        display: none;
      }
      .mpvr-chart-header {
        display: flex;
        align-items: center;
        justify-content: space-between;
        gap: 10px;
        padding: 9px 12px;
        background: #0f172a;
        color: #ffffff;
        user-select: none;
      }
      .mpvr-chart-title {
        font-weight: 600;
        font-size: 13.5px;
        white-space: nowrap;
      }
      .mpvr-chart-controls {
        display: flex;
        align-items: center;
        gap: 6px;
      }
      .mpvr-chart-body {
        flex: 1;
        min-height: 0;
        display: flex;
        flex-direction: column;
        padding: 10px 12px;
        gap: 8px;
      }
      .mpvr-chart-tabs {
        display: flex;
        flex-wrap: wrap;
        gap: 6px;
      }
      .mpvr-chart-tab {
        border: 1px solid #cbd5e1;
        background: #f8fafc;
        color: #334155;
        border-radius: 999px;
        padding: 3px 10px;
        font-size: 12px;
        font-weight: 600;
        cursor: pointer;
      }
      .mpvr-chart-tab.active {
        background: #2563eb;
        border-color: #2563eb;
        color: #ffffff;
      }
      .mpvr-late-bar {
        display: flex;
        align-items: center;
        flex-wrap: wrap;
        gap: 6px;
        padding: 6px 8px;
        background: #fffbeb;
        border: 1px solid #fde68a;
        border-radius: 8px;
        font-size: 12px;
      }
      .mpvr-late-title {
        font-weight: 700;
        color: #92400e;
        white-space: nowrap;
      }
      .mpvr-late-chips {
        display: flex;
        flex-wrap: wrap;
        gap: 4px;
        align-items: center;
      }
      .mpvr-late-chip {
        background: #fef3c7;
        border: 1px solid #f59e0b;
        color: #92400e;
        font-weight: 700;
        border-radius: 999px;
        padding: 1px 7px;
        font-size: 11.5px;
      }
      .mpvr-late-empty {
        color: #78716c;
        font-size: 11.5px;
      }
      .mpvr-chart-summary {
        font-size: 12px;
        color: #1e293b;
        background: #f1f5f9;
        border-radius: 6px;
        padding: 6px 8px;
        display: flex;
        flex-direction: column;
        gap: 2px;
      }
      .mpvr-chart-canvas-wrap {
        flex: 1;
        min-height: 200px;
        overscroll-behavior: contain;
        border: 1px solid #e2e8f0;
        border-radius: 8px;
        background: #ffffff;
      }
      .mpvr-chart-canvas-wrap.mode-horizontal {
        overflow-x: auto;
        overflow-y: hidden;
      }
      .mpvr-chart-canvas-wrap.mode-vertical {
        overflow-x: hidden;
        overflow-y: auto;
      }
      .mpvr-follow-btn {
        background: #10b981 !important;
        color: #ffffff !important;
        font-weight: 600;
      }
      .mpvr-follow-btn:hover {
        background: #059669 !important;
      }
      .mpvr-chart-svg {
        display: block;
      }
      .mpvr-chart-legend {
        display: flex;
        flex-wrap: wrap;
        gap: 10px;
        font-size: 11px;
        color: #475569;
        align-items: center;
      }
      .mpvr-chart-legend span {
        display: inline-flex;
        align-items: center;
        gap: 4px;
      }
      .mpvr-lg-dot {
        display: inline-block;
        width: 9px;
        height: 9px;
        border-radius: 50%;
      }
      .mpvr-lg-dot.normal { background: #2563eb; }
      .mpvr-lg-dot.skip { background: #94a3b8; }
      .mpvr-lg-dot.late { background: #f59e0b; border-radius: 2px; transform: rotate(45deg); }
      .mpvr-lg-dot.active { background: #ef4444; }
      .mpvr-lg-dot.target { background: #10b981; }

      /* Right Panel Controls */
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
        gap: 4px;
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
      .mpvr-pace-line {
        padding-left: 20px;
        font-size: 11px;
        color: #475569;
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
        max-height: 88px;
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
            <span>🔊 看診語音報號助手 v1.4</span>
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
              <button type="button" class="mpvr-btn-link" id="mpvr-reset-stats-btn" title="清除本診所累積的歷史速度與時間軸紀錄">
                重設紀錄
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
            <div class="mpvr-section-title">3. 語音與音效參數</div>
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
            <div class="mpvr-inline-row">
              <label class="mpvr-radio-label" title="開啟後可防止原網頁對未勾選的診間發出叮咚提示音">
                <input type="checkbox" id="mpvr-mute-page-audio" ${config.mutePageAudio ? 'checked' : ''} />
                <span>靜音原網頁叮咚聲（避免未勾選診間出聲）</span>
              </label>
            </div>
          </div>

          <div class="mpvr-section">
            <div class="mpvr-section-title">最近播報紀錄</div>
            <div class="mpvr-logs" id="mpvr-logs">
              <div style="color:#9ca3af;">尚無播報紀錄；即使不開語音，頁面仍會靜音背景學習速度。</div>
            </div>
          </div>

          <div class="mpvr-footer">
            <span id="mpvr-status-text">🧠 背景學習中（語音待命）</span>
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
    const mutePageAudioEl = document.getElementById('mpvr-mute-page-audio');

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
          ? `開始監控，${selectedNames.join('、')}`
          : '請勾選至少一個診間';
        speakText(startMsg, { interrupt: true, repeat: 1 });
        addLog(startMsg, 'info');
      } else {
        if ('speechSynthesis' in window) window.speechSynthesis.cancel();
        addLog('已暫停語音報號（背景學習仍持續進行）', 'info');
      }
    });

    testBtn.addEventListener('click', () => {
      const sampleRoom =
        discoveredRooms.find((r) => config.rooms[r.id]?.selected) || discoveredRooms[0];
      const name = sampleRoom ? sampleRoom.speechName : '一診';
      const num = sampleRoom && sampleRoom.lastNum !== null ? sampleRoom.lastNum : 36;
      const speechSample = `${name}，${numberToChinese(num)}號，請到診所報到`;
      speakText(speechSample, { interrupt: true, repeat: 1 });
      addLog(`測試語音：${name} ${num}號，請到診所報到`, 'info');
    });

    resetStatsBtn.addEventListener('click', () => {
      if (!confirm('確定要清除累積的歷史看診速度與今日時間軸紀錄嗎？')) return;
      historyStats = {};
      sessionStats = {};
      timelineStore = {};
      saveHistoryStats();
      saveTimelineStore();
      const nowMs = Date.now();
      discoveredRooms.forEach((r) => {
        ensureRoomSessionStats(r.id, r.lastNum, nowMs);
        ensureRoomTimeline(r.id, r.lastNum, nowMs);
      });
      updateRoomBadges();
      renderTimelineChart();
      addLog('已重設歷史速度與時間軸紀錄', 'info');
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
      renderTimelineChart();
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

    mutePageAudioEl.addEventListener('change', () => {
      config.mutePageAudio = mutePageAudioEl.checked;
      saveConfig();
      applyDomAudioMute();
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
        <div class="mpvr-pace-line" data-role="pace"></div>
        <div class="mpvr-eta-box" data-role="eta"></div>
      `;

      const checkEl = item.querySelector('.mpvr-room-check');
      const myNumEl = item.querySelector('.mpvr-my-num');

      checkEl.addEventListener('change', () => {
        config.rooms[room.id] = {
          ...(config.rooms[room.id] || {}),
          selected: checkEl.checked
        };
        if (checkEl.checked) {
          config.chartRoomId = room.id;
          renderChartTabs();
        }
        saveConfig();
        updateNearHint();
        updateRoomBadges();
        renderTimelineChart();
      });

      myNumEl.addEventListener('input', () => {
        config.rooms[room.id] = {
          ...(config.rooms[room.id] || {}),
          myNumber: myNumEl.value.trim()
        };
        saveConfig();
        updateNearHint();
        updateRoomBadges();
        renderTimelineChart();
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
      const paceLine = item.querySelector('[data-role="pace"]');
      const etaBox = item.querySelector('[data-role="eta"]');
      const roomCfg = config.rooms[room.id] || {};
      const myNum = parseCallNumber(roomCfg.myNumber);

      if (numBadge) {
        numBadge.textContent = `目前：${room.lastRaw || '--'}`;
        numBadge.classList.toggle('inactive', room.lastNum === null);
      }

      const pace = getRoomPaceSummary(room.id);
      if (paceLine) {
        if (pace.ready) {
          paceLine.textContent = `平均每號：約 ${pace.avgMinPerNum.toFixed(1)} 分（本次 ${pace.sessCount} / 歷史 ${pace.histCount} 筆）`;
        } else {
          paceLine.textContent = '平均每號：背景學習中（等待有效跳號）';
        }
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
        const tl = timelineStore[room.id];
        const baseNum = tl && tl.highWaterMark !== null ? tl.highWaterMark : room.lastNum;
        if (myNum !== null && baseNum !== null && myNum > baseNum) {
          const diff = myNum - baseNum;
          const pred = predictWaitTime(room.id, diff);
          etaBox.style.display = 'flex';
          if (pred && pred.ready) {
            const rangeText =
              pred.minMin === pred.maxMin
                ? `約 ${pred.expectedMin} 分`
                : `${pred.minMin}~${pred.maxMin} 分`;
            etaBox.innerHTML = `
              <div class="mpvr-eta-main">⏱ 預估等待約 ${pred.expectedMin} 分鐘（約 ${pred.etaTimeStr} 到號）</div>
              <div class="mpvr-eta-meta">
                區間 ${rangeText}（過號插槽估 ${pred.lateSlotProbPct}%）
              </div>
            `;
          } else {
            etaBox.innerHTML = `
              <div class="mpvr-eta-main">⏱ 動態學習中：等待下一次有效跳號後預測</div>
              <div class="mpvr-eta-meta">已考量每兩號插一過號與瞬間跳號規則</div>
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
        ? '🔊 語音監控中 + 背景學習'
        : '🧠 背景學習中（語音待命）';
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

  function escapeHtmlAttr(str) {
    return escapeHtml(str).replace(/'/g, '&#39;');
  }

  // ---------- Bootstrap ----------
  function init() {
    applyDomAudioMute = setupPageAudioMuter();

    if ('speechSynthesis' in window) {
      refreshVoices();
      window.speechSynthesis.addEventListener('voiceschanged', refreshVoices);
    }

    injectStyles();
    discoverRooms();
    createChartPanel();
    createPanel();
    attachObservers();
    startPolling();
    checkAllRooms('init');

    setTimeout(() => {
      if (discoveredRooms.length === 0) {
        discoverRooms();
        attachObservers();
        renderRoomList();
        renderChartTabs();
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
