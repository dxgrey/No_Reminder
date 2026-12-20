// ==UserScript==
// @name         Mainpi 看診進度語音報號助手
// @namespace    https://github.com/dxgrey/No_Reminder
// @version      1.0.0
// @description  在 mainpi.com 看診進度頁選擇監控診間、設定每號提醒或靠近再報與自己的號碼（預設 6 號前提醒報到），號碼變動時自動中文語音報號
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

  const STORAGE_KEY = `mpvr_cfg_${location.pathname}${location.search}`;
  const POLL_INTERVAL_MS = 2000;
  const MAX_LOGS = 8;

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
  let config = loadConfig();
  let monitoringActive = false; // 每次載入頁面需由使用者點一次按鈕以解鎖 Chrome 語音自動播放
  let discoveredRooms = []; // [{ id, label, speechName, el, lastRaw, lastNum }]
  let observers = [];
  let pollTimer = null;
  let logs = [];
  let cachedVoices = [];

  // ---------- Storage Helpers ----------
  function loadConfig() {
    try {
      let raw = null;
      if (typeof GM_getValue === 'function') {
        raw = GM_getValue(STORAGE_KEY, null);
      } else {
        raw = localStorage.getItem(STORAGE_KEY);
      }
      if (!raw) return structuredCloneSafe(DEFAULT_CONFIG);
      const parsed = typeof raw === 'string' ? JSON.parse(raw) : raw;
      return {
        ...structuredCloneSafe(DEFAULT_CONFIG),
        ...parsed,
        rooms: { ...(parsed.rooms || {}) }
      };
    } catch (err) {
      console.warn('[MPVR] 讀取設定失敗，使用預設值:', err);
      return structuredCloneSafe(DEFAULT_CONFIG);
    }
  }

  function saveConfig() {
    try {
      const serialized = JSON.stringify(config);
      if (typeof GM_setValue === 'function') {
        GM_setValue(STORAGE_KEY, serialized);
      } else {
        localStorage.setItem(STORAGE_KEY, serialized);
      }
    } catch (err) {
      console.warn('[MPVR] 儲存設定失敗:', err);
    }
  }

  function structuredCloneSafe(obj) {
    return JSON.parse(JSON.stringify(obj));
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
    if (!rawLabel) return `第 ${fallbackIndex + 1} 診`;
    let name = rawLabel
      .replace(/[（(][^）)]*[）)]/g, '') // 移除括號內備註，例如 (請提前五號報到)
      .replace(/看診號碼|目前看診|看診進度/g, '')
      .replace(/\s+/g, ' ')
      .trim();
    return name || rawLabel.trim();
  }

  function findLabelForSpan(spanEl, idx) {
    const row = spanEl.closest('.row') || spanEl.parentElement;
    if (row) {
      let sibling = row.previousElementSibling;
      let steps = 0;
      while (sibling && steps < 6) {
        // 若已碰到上一個診間的號碼區塊就停止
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
    return `診間 ${idx + 1}`;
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

    const prevMap = new Map(discoveredRooms.map((r) => [r.id, r]));
    const rooms = spans.map((el, idx) => {
      const id = el.id;
      const label = findLabelForSpan(el, idx);
      const speechName = cleanSpeechName(label, idx);
      const rawText = (el.textContent || '').trim();
      const num = parseCallNumber(rawText);
      const prev = prevMap.get(id);

      // 初始化該診間設定（若尚未存過）
      if (!config.rooms[id]) {
        config.rooms[id] = {
          selected: idx === 0, // 預設勾選第一個診間
          myNumber: ''
        };
      }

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
      if (diff === 0) {
        message = `${room.speechName}，目前看診號碼 ${newNum} 號，已經輪到您的號碼，請立即報到！`;
        level = 'urgent';
      } else if (diff > 0 && diff <= leadCount) {
        message = `${room.speechName}，目前看診號碼 ${newNum} 號，距離您的號碼 ${myNum} 號還有 ${diff} 號，該準備去診所報到了！`;
        level = 'alert';
      } else if (diff < 0 && diff >= -2) {
        if (config.mode === 'all' || diff === -1) {
          message = `${room.speechName}，目前看診號碼 ${newNum} 號，您的號碼 ${myNum} 號已過號，請確認報到狀況。`;
          level = 'warn';
        }
      } else if (config.mode === 'all') {
        message = `${room.speechName}，目前看診號碼 ${newNum} 號。`;
      }
    } else if (config.mode === 'all') {
      message = `${room.speechName}，目前看診號碼 ${newNum} 號。`;
    }

    if (message) {
      speakText(message);
      addLog(message, level);
    }
  }

  function checkAllRooms(source = 'poll') {
    // 確保元素仍掛在 DOM 上；若網頁重新渲染節點則重新抓取
    if (discoveredRooms.some((r) => !document.body.contains(r.el))) {
      discoverRooms();
      attachObservers();
      renderRoomList();
    }

    let anyChanged = false;
    for (const room of discoveredRooms) {
      const rawText = (room.el.textContent || '').trim();
      const newNum = parseCallNumber(rawText);

      if (rawText !== room.lastRaw) {
        const oldNum = room.lastNum;
        room.lastRaw = rawText;
        room.lastNum = newNum;
        anyChanged = true;

        // 僅在變成有效號碼且與前一次不同時觸發報號
        if (newNum !== null && newNum !== oldNum) {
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
        width: 340px;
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
      }
      .mpvr-room-item {
        display: flex;
        flex-direction: column;
        gap: 4px;
        padding: 6px 0;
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
        max-height: 96px;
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
            <span>🔊 看診語音報號助手</span>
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
            <div class="mpvr-section-title">1. 選擇監控診間 &amp; 填入我的號碼</div>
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
        // 同步目前各診間基準號碼，避免剛開啟就誤報舊號碼
        discoveredRooms.forEach((r) => {
          r.lastRaw = (r.el.textContent || '').trim();
          r.lastNum = parseCallNumber(r.lastRaw);
        });
        const selectedNames = discoveredRooms
          .filter((r) => config.rooms[r.id]?.selected)
          .map((r) => r.speechName);

        const startMsg = selectedNames.length
          ? `已啟用語音報號，正在監控 ${selectedNames.join('、')}`
          : '已啟用語音報號，請勾選至少一個診間';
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
      const num = sampleRoom && sampleRoom.lastNum !== null ? sampleRoom.lastNum : 25;
      const sample = `${name}，語音測試，目前看診號碼 ${num} 號，距離您的號碼還有 ${config.leadCount} 號，該準備去診所報到了。`;
      speakText(sample, { interrupt: true, repeat: 1 });
      addLog(`測試語音：${name}（目前 ${num} 號）`, 'info');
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
            proxTag.textContent = `剩 ${diff} 號，該報到了`;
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

    // 若頁面初始診間元素由 AJAX 稍後才插入，延遲再補掃一次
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
