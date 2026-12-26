// ==UserScript==
// @name         Mainpi 看診進度語音報號助手
// @namespace    https://github.com/dxgrey/No_Reminder
// @version      3.0.2
// @description  在 mainpi.com 看診進度頁提供專注候診模式＋深色主題、紅綠燈行動卡、即時讀秒心跳環、里程碑智慧語音與中文人聲選擇、家庭暱稱播報、網頁靜默斷線自癒、雙軌過號佇列預測模型、通勤出發倒數、PiP 懸浮窗、歷史熱力圖與 GitHub Gist 雲端同步
// @author       dxgrey
// @match        https://www.mainpi.com/query*
// @downloadURL  https://raw.githubusercontent.com/dxgrey/No_Reminder/main/mainpi-voice-reminder.user.js
// @updateURL    https://raw.githubusercontent.com/dxgrey/No_Reminder/main/mainpi-voice-reminder.user.js
// @grant        GM_getValue
// @grant        GM_setValue
// @grant        GM_addStyle
// @grant        GM_xmlhttpRequest
// @grant        GM_notification
// @connect      api.github.com
// @run-at       document-idle
// ==/UserScript==

(function () {
  'use strict';

  function resolveClinicId() {
    try {
      const params = new URLSearchParams(location.search || '');
      const id = (params.get('i') || '').trim();
      if (id) return id.replace(/[^a-zA-Z0-9_-]/g, '_');
    } catch (_) {}
    const pathSlug = (location.pathname || 'default').replace(/[^a-zA-Z0-9_-]/g, '_');
    return pathSlug || 'default';
  }

  const CLINIC_ID = resolveClinicId();
  const LEGACY_PAGE_KEY = `${location.pathname}${location.search}`;
  const V2_MIGRATED_CLINIC_KEY = 'mpvr_v2_migrated_clinic_v3';
  const CONFIG_KEY = `mpvr_cfg_c_${CLINIC_ID}_v3`;
  const STATS_KEY = `mpvr_stats_c_${CLINIC_ID}_v3`;
  const TIMELINE_KEY = `mpvr_timeline_c_${CLINIC_ID}_v3`;
  const CLOUD_CFG_KEY = 'mpvr_cloud_cfg_v1';
  const VOICE_LOCK_KEY = 'mpvr_voice_owner_tab_v1';

  const TAB_ID = `tab_${Date.now()}_${Math.random().toString(36).slice(2, 8)}`;
  const POLL_INTERVAL_MS = 2000;
  const THROTTLE_GAP_MS = 20000; // 超過 20 秒未輪詢代表分頁曾被瀏覽器節流或凍結
  const MAX_LOGS = 8;
  const TIMELINE_TTL_MS = 8 * 60 * 60 * 1000;
  const LATE_EXPIRE_MS = 90 * 60 * 1000; // 過號列表 90 分鐘未出現自動移出
  const CLOUD_SYNC_DEBOUNCE_MS = 3 * 60 * 1000;
  const STORAGE_FLUSH_INTERVAL_MS = 10 * 60 * 1000; // Level 2：RAM 緩衝 10 分鐘批次寫入 SSD
  const CONFIG_SAVE_DEBOUNCE_MS = 500;
  const VOICE_CHANNEL_NAME = 'mpvr_voice_lock_bc_v1';

  // 時間預測與邊界防護參數
  const QUICK_SKIP_SEC = 30;
  const MISCLICK_UNDO_SEC = 12; // 進 1 號後 12 秒內退回上一號視為誤按退號
  const MIN_VALID_CONSULT_SEC = 30;
  const MAX_VALID_STEP_SEC = 2700; // 45 分鐘以上視為跨診次休診
  const OUTLIER_ABS_SEC = 1200; // 單號超過 20 分鐘（或基準 4.5 倍）視為醫師暫離離群值
  const OUTLIER_RATIO = 4.5;
  const STALL_WARN_MS = 15 * 60 * 1000; // 開診中超過 15 分鐘無變動時提醒檢查
  const AUTO_CLOSE_IDLE_MS = 45 * 60 * 1000; // 超過 45 分鐘無變動自動推定休診（忘記歸零 --）
  const AUTO_CLOSE_NIGHT_IDLE_MS = 25 * 60 * 1000; // 21:30 後超過 25 分鐘無變動自動推定已下班休診
  const MAX_VALID_JUMP = 10;
  const LATE_INSERT_RATIO_MIN = 1.65;
  const LATE_INSERT_RATIO_MAX = 3.5;
  const DEFAULT_LATE_SLOT_PROB = 0.35;
  const DEFAULT_SKIP_RATE = 0.12; // 初始未到場／跳號率先驗（12%）

  const PERIOD_LABELS = {
    morning: '早診',
    afternoon: '午診',
    evening: '晚診'
  };

  const DAY_KEYS = ['sun', 'mon', 'tue', 'wed', 'thu', 'fri', 'sat'];
  const DAY_LABELS = {
    sun: '週日',
    mon: '週一',
    tue: '週二',
    wed: '週三',
    thu: '週四',
    fri: '週五',
    sat: '週六'
  };

  const DEFAULT_CONFIG = {
    mode: 'all',
    leadCount: 6,
    commuteMin: 0,
    rate: 1.0,
    volume: 1.0,
    repeat: 1,
    voiceName: '',
    mutePageAudio: true,
    desktopNotify: true,
    chimeBeforeSpeech: true,
    autoReloadOnFreeze: true,
    zenMode: false,
    darkMode: false,
    collapsed: false,
    chartCollapsed: false,
    chartOrientation: 'horizontal',
    chartZoom: 1.0,
    showFutureNumbers: true,
    chartRoomId: '',
    cloudSectionOpen: false,
    rooms: {}
  };

  const DEFAULT_CLOUD_CONFIG = {
    gistId: '',
    token: '',
    filename: 'mainpi-stats.json',
    autoSync: true,
    lastSyncAt: null,
    lastSyncStatus: '尚未設定雲端同步'
  };

  // Runtime state
  let config = loadAndMigrateConfig();
  let cloudConfig = loadCloudConfig();
  let historyStats = loadAndMigrateHistoryStats();
  let timelineStore = loadAndMigrateTimelineStore();
  let sessionStats = {};

  let monitoringActive = false;
  let discoveredRooms = [];
  let observers = [];
  let pollTimer = null;
  let cloudSyncTimer = null;
  let cloudSyncInFlight = false;
  let logs = [];
  let cachedVoices = [];
  let chartAutoFollow = true;
  let lastChartRenderKey = '';
  let lastZenHeroKey = '';
  let lastPipRenderKey = '';
  let cachedChartWrapW = 0;
  let cachedChartWrapH = 0;
  let svgTooltipsBound = false;
  let isChartHovering = false;
  let isChartDragging = false;
  let pipWindow = null;
  let originalDocTitle = document.title || 'Mainpi';
  let lastFaviconKey = '';
  let leaveAlertedKeys = new Set();
  let milestoneAlertedKeys = new Set();
  let lastEtaSnapshot = {};
  let lastEtaReason = {};
  let targetWatchStart = {};
  let completedSummaryShown = new Set();
  let heartbeatTimer = null;
  let lastFreezeProbeTs = 0;
  let freezeProbeInFlight = false;
  let freezeProbeStatus = '';
  let chimeAudioCtx = null;
  let chimeSuspendTimer = null;
  let voiceChannel = null;
  let dirtyStorage = { config: false, cloud: false, stats: false, timeline: false };
  let storageFlushTimer = null;
  let configDebounceTimer = null;
  let applyDomAudioMute = () => {};
  let lastPollTickTs = Date.now();
  let lastAnyRoomChangeTs = Date.now();
  let lastSpeakStartTs = 0;

  // ---------- Storage Helpers & Migration ----------
  function structuredCloneSafe(obj) {
    return JSON.parse(JSON.stringify(obj));
  }

  function getTodayDateStr() {
    const d = new Date();
    return `${d.getFullYear()}-${String(d.getMonth() + 1).padStart(2, '0')}-${String(d.getDate()).padStart(2, '0')}`;
  }

  function getDayKey(dateObj = new Date()) {
    return DAY_KEYS[dateObj.getDay()] || 'mon';
  }

  function inferPeriodFromHour(dateObj = new Date(), currentNum = null) {
    // 依表定時段（早 08:00-12:00 / 午 15:00-18:00 / 晚 18:30-21:30）全自動判定：
    // - 14:45 前：必為早診（含熱門醫師超時看到 14:00~14:30）
    // - 14:45~18:14：必為午診
    // - 18:15~19:44（午診超時 vs 晚診剛開重疊帶）：換診必從頭計號（1 或 201），
    //   若開頁時相對號位 >= 35 代表為午診超時，否則為晚診新開診
    // - 19:45 後：必為晚診
    const mins = dateObj.getHours() * 60 + dateObj.getMinutes();
    if (mins < 14 * 60 + 45) return 'morning';
    if (mins < 18 * 60 + 15) return 'afternoon';
    if (mins < 19 * 60 + 45) {
      if (currentNum !== null && Number.isFinite(currentNum) && currentNum > 0) {
        const posInBlock = ((currentNum - 1) % 100) + 1;
        if (posInBlock >= 35) return 'afternoon';
      }
      return 'evening';
    }
    return 'evening';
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

  function canInheritGlobalV2() {
    const owner = loadJsonRaw(V2_MIGRATED_CLINIC_KEY);
    if (!owner) {
      saveJson(V2_MIGRATED_CLINIC_KEY, CLINIC_ID);
      return true;
    }
    return owner === CLINIC_ID;
  }

  function loadAndMigrateConfig() {
    const v3 = loadJsonRaw(CONFIG_KEY);
    if (v3 && typeof v3 === 'object') {
      return {
        ...structuredCloneSafe(DEFAULT_CONFIG),
        ...v3,
        commuteMin: clamp(Number(v3.commuteMin) || 0, 0, 180),
        chartZoom: clamp(Number(v3.chartZoom) || 1.0, 0.4, 3.0),
        rooms: { ...(v3.rooms || {}) }
      };
    }
    const inheritV2 = canInheritGlobalV2();
    const legacy =
      (inheritV2 ? loadJsonRaw('mpvr_cfg_global_v2') : null) ||
      loadJsonRaw(`mpvr_cfg_${LEGACY_PAGE_KEY}`) ||
      (inheritV2 ? loadJsonRaw('mpvr_cfg_/query?i=851') || loadJsonRaw('mpvr_cfg_/query') : null);
    const merged = {
      ...structuredCloneSafe(DEFAULT_CONFIG),
      ...(legacy || {}),
      commuteMin: clamp(Number(legacy && legacy.commuteMin) || 0, 0, 180),
      chartZoom: clamp(Number(legacy && legacy.chartZoom) || 1.0, 0.4, 3.0),
      rooms: { ...((legacy && legacy.rooms) || {}) }
    };
    saveJson(CONFIG_KEY, merged);
    return merged;
  }

  function loadCloudConfig() {
    const saved = loadJsonRaw(CLOUD_CFG_KEY);
    return {
      ...structuredCloneSafe(DEFAULT_CLOUD_CONFIG),
      ...(saved && typeof saved === 'object' ? saved : {})
    };
  }

  function loadAndMigrateHistoryStats() {
    const v3 = loadJsonRaw(STATS_KEY);
    if (v3 && typeof v3 === 'object') return v3;

    const inheritV2 = canInheritGlobalV2();
    const legacy =
      (inheritV2 ? loadJsonRaw('mpvr_stats_global_v2') : null) ||
      loadJsonRaw(`mpvr_stats_${LEGACY_PAGE_KEY}`) ||
      (inheritV2 ? loadJsonRaw('mpvr_stats_/query?i=851') || loadJsonRaw('mpvr_stats_/query') : null) ||
      {};
    if (Object.keys(legacy).length > 0) {
      saveJson(STATS_KEY, legacy);
    }
    return legacy;
  }

  function normalizeLateList(rawList, fallbackTs) {
    if (!Array.isArray(rawList)) return [];
    const map = new Map();
    for (const item of rawList) {
      if (typeof item === 'number' && Number.isFinite(item)) {
        map.set(item, { num: item, addedAt: fallbackTs });
      } else if (item && typeof item === 'object' && Number.isFinite(item.num)) {
        map.set(item.num, { num: item.num, addedAt: item.addedAt || fallbackTs });
      }
    }
    return Array.from(map.values()).sort((a, b) => a.num - b.num);
  }

  function loadAndMigrateTimelineStore() {
    const v3Raw = loadJsonRaw(TIMELINE_KEY);
    const inheritV2 = !v3Raw && canInheritGlobalV2();
    const raw =
      v3Raw ||
      (inheritV2 ? loadJsonRaw('mpvr_timeline_global_v2') : null) ||
      loadJsonRaw(`mpvr_timeline_${LEGACY_PAGE_KEY}`) ||
      (inheritV2 ? loadJsonRaw('mpvr_timeline_/query?i=851') || loadJsonRaw('mpvr_timeline_/query') : null) ||
      {};

    const now = Date.now();
    const today = getTodayDateStr();
    const cleaned = {};
    let needsWrite = !v3Raw && Object.keys(raw || {}).length > 0;

    for (const [roomId, data] of Object.entries(raw || {})) {
      if (!data) continue;
      const sameDay = !data.dateStr || data.dateStr === today;
      const withinTtl = data.updatedAt && now - data.updatedAt < TIMELINE_TTL_MS;
      if (sameDay && withinTtl) {
        const rawEvents = Array.isArray(data.events) ? data.events : [];
        const cleanEvents = rawEvents.filter((ev) => ev && Number.isFinite(ev.num) && ev.num > 0);
        const rawLate = normalizeLateList(data.lateList, data.updatedAt || now);
        const cleanLate = rawLate.filter((item) => item.num > 0);
        if (cleanEvents.length !== rawEvents.length || cleanLate.length !== rawLate.length) {
          needsWrite = true;
        }
        const firstEvt = cleanEvents.length ? cleanEvents[0] : null;
        const firstTs = firstEvt ? firstEvt.ts : data.updatedAt;
        const rawHwm = data.highWaterMark ?? null;
        if (rawHwm !== null && rawHwm <= 0) needsWrite = true;
        cleaned[roomId] = {
          dateStr: today,
          dayKey: data.dayKey || getDayKey(new Date(firstTs)),
          sessionPeriod: data.sessionPeriod || inferPeriodFromHour(new Date(firstTs), firstEvt ? firstEvt.num : null),
          isClosed: Boolean(data.isClosed),
          autoClosed: Boolean(data.autoClosed),
          highWaterMark: rawHwm !== null && rawHwm > 0 ? rawHwm : null,
          lateList: cleanLate,
          events: cleanEvents,
          updatedAt: data.updatedAt
        };
      } else {
        needsWrite = true;
      }
    }
    if (needsWrite) {
      saveJson(TIMELINE_KEY, cleaned);
    }
    return cleaned;
  }

  function scheduleStorageFlush() {
    if (storageFlushTimer) return;
    storageFlushTimer = setTimeout(() => {
      storageFlushTimer = null;
      flushDirtyStorage(false);
    }, STORAGE_FLUSH_INTERVAL_MS);
  }

  function flushDirtyStorage(includeConfig = true) {
    if (includeConfig && configDebounceTimer) {
      clearTimeout(configDebounceTimer);
      configDebounceTimer = null;
    }
    if (includeConfig && dirtyStorage.config) {
      dirtyStorage.config = false;
      saveJson(CONFIG_KEY, config);
    }
    if (dirtyStorage.cloud) {
      dirtyStorage.cloud = false;
      saveJson(CLOUD_CFG_KEY, cloudConfig);
    }
    if (dirtyStorage.stats) {
      dirtyStorage.stats = false;
      saveJson(STATS_KEY, historyStats);
    }
    if (dirtyStorage.timeline) {
      dirtyStorage.timeline = false;
      saveJson(TIMELINE_KEY, timelineStore);
    }
  }

  function saveConfig(immediate = false) {
    dirtyStorage.config = true;
    if (immediate) {
      if (configDebounceTimer) {
        clearTimeout(configDebounceTimer);
        configDebounceTimer = null;
      }
      dirtyStorage.config = false;
      saveJson(CONFIG_KEY, config);
      return;
    }
    if (configDebounceTimer) clearTimeout(configDebounceTimer);
    configDebounceTimer = setTimeout(() => {
      configDebounceTimer = null;
      if (dirtyStorage.config) {
        dirtyStorage.config = false;
        saveJson(CONFIG_KEY, config);
      }
    }, CONFIG_SAVE_DEBOUNCE_MS);
  }

  function saveCloudConfig() {
    dirtyStorage.cloud = false;
    saveJson(CLOUD_CFG_KEY, cloudConfig);
  }

  function saveHistoryStats(immediate = false) {
    dirtyStorage.stats = true;
    if (immediate) {
      dirtyStorage.stats = false;
      saveJson(STATS_KEY, historyStats);
      return;
    }
    scheduleStorageFlush();
  }

  function saveTimelineStore(immediate = false) {
    dirtyStorage.timeline = true;
    if (immediate) {
      dirtyStorage.timeline = false;
      saveJson(TIMELINE_KEY, timelineStore);
      return;
    }
    scheduleStorageFlush();
  }

  function debounce(fn, delayMs) {
    let timer = null;
    return function (...args) {
      if (timer) clearTimeout(timer);
      timer = setTimeout(() => {
        timer = null;
        fn.apply(this, args);
      }, delayMs);
    };
  }

  // ---------- Multi-Tab Voice Lock (Pure-RAM BroadcastChannel, Zero SSD Writes) ----------
  function initVoiceChannel() {
    if (typeof BroadcastChannel !== 'function' || voiceChannel) return;
    try {
      voiceChannel = new BroadcastChannel(VOICE_CHANNEL_NAME);
      voiceChannel.onmessage = (e) => {
        const msg = e && e.data;
        if (!msg || msg.tabId === TAB_ID) return;
        if (msg.type === 'PING' && monitoringActive) {
          voiceChannel.postMessage({ type: 'ACTIVE', tabId: TAB_ID });
        } else if (msg.type === 'ACTIVE' && monitoringActive) {
          addLog('⚠️ 偵測到另一個分頁也開啟了語音報號，建議關閉其中一個避免回音', 'warn');
        }
      };
    } catch (_) {
      voiceChannel = null;
    }
  }

  function claimVoiceLock() {
    initVoiceChannel();
    if (voiceChannel) {
      try {
        voiceChannel.postMessage({ type: 'PING', tabId: TAB_ID });
      } catch (_) {}
    }
  }

  function refreshVoiceLockIfActive() {
    // 已改為純記憶體 BroadcastChannel，不寫入 localStorage／SSD
  }

  function releaseVoiceLock() {
    // 關閉分頁時一併把 RAM 緩衝資料刷寫回 SSD
    flushDirtyStorage(true);
  }

  window.addEventListener('pagehide', () => flushDirtyStorage(true));
  window.addEventListener('beforeunload', releaseVoiceLock);

  // ---------- Cloud Sync (GitHub Gist) & JSON Export/Import ----------
  function mergeBucket(localB, remoteB) {
    if (!localB) return remoteB ? structuredCloneSafe(remoteB) : null;
    if (!remoteB) return structuredCloneSafe(localB);

    const lCount = Number(localB.totalSamples) || 0;
    const rCount = Number(remoteB.totalSamples) || 0;
    if (lCount === 0) return structuredCloneSafe(remoteB);
    if (rCount === 0) return structuredCloneSafe(localB);

    const lTs = Number(localB.updatedAt) || 0;
    const rTs = Number(remoteB.updatedAt) || 0;

    if (lTs === rTs) {
      return structuredCloneSafe(lCount >= rCount ? localB : remoteB);
    }

    const totalW = lCount + rCount;
    const blend = (lv, rv, fallback) => {
      if (lv == null && rv == null) return fallback;
      if (lv == null) return rv;
      if (rv == null) return lv;
      return (lv * lCount + rv * rCount) / totalW;
    };

    const mergedRecent = [
      ...(lTs <= rTs ? localB.recentBaseSamples || [] : remoteB.recentBaseSamples || []),
      ...(lTs <= rTs ? remoteB.recentBaseSamples || [] : localB.recentBaseSamples || [])
    ].slice(-25);

    return {
      normalSec: blend(localB.normalSec, remoteB.normalSec, null),
      effectiveSecPerNum: blend(localB.effectiveSecPerNum, remoteB.effectiveSecPerNum, null),
      lateInsertProb: clamp(
        blend(localB.lateInsertProb, remoteB.lateInsertProb, DEFAULT_LATE_SLOT_PROB),
        0.05,
        0.95
      ),
      skipRate: clamp(
        blend(localB.skipRate, remoteB.skipRate, DEFAULT_SKIP_RATE),
        0.0,
        0.5
      ),
      macroSecPerNum: blend(localB.macroSecPerNum, remoteB.macroSecPerNum, null),
      macroSamples: Math.max(Number(localB.macroSamples) || 0, Number(remoteB.macroSamples) || 0),
      totalSamples: Math.max(lCount, rCount),
      recentBaseSamples: mergedRecent,
      updatedAt: Math.max(lTs, rTs)
    };
  }

  function mergeHistoryStats(localStats, remoteStats) {
    const merged = {};
    const roomIds = new Set([
      ...Object.keys(localStats || {}),
      ...Object.keys(remoteStats || {})
    ]);

    for (const roomId of roomIds) {
      const l = localStats && localStats[roomId];
      const r = remoteStats && remoteStats[roomId];
      const base = mergeBucket(l, r) || {};

      const periods = {};
      for (const p of ['morning', 'afternoon', 'evening']) {
        const lp = l && l.periods && l.periods[p];
        const rp = r && r.periods && r.periods[p];
        if (lp || rp) periods[p] = mergeBucket(lp, rp);
      }
      base.periods = periods;

      const slots = {};
      const slotKeys = new Set([
        ...Object.keys((l && l.slots) || {}),
        ...Object.keys((r && r.slots) || {})
      ]);
      for (const sk of slotKeys) {
        const ls = l && l.slots && l.slots[sk];
        const rs = r && r.slots && r.slots[sk];
        if (ls || rs) slots[sk] = mergeBucket(ls, rs);
      }
      base.slots = slots;

      merged[roomId] = base;
    }
    return merged;
  }

  function gmRequestJson({ method, url, token, body }) {
    return new Promise((resolve, reject) => {
      if (typeof GM_xmlhttpRequest !== 'function') {
        reject(new Error('目前環境未支援 GM_xmlhttpRequest'));
        return;
      }
      const headers = {
        Accept: 'application/vnd.github+json',
        'X-GitHub-Api-Version': '2022-11-28'
      };
      if (token) headers.Authorization = `Bearer ${token}`;
      if (body) headers['Content-Type'] = 'application/json';

      GM_xmlhttpRequest({
        method,
        url,
        headers,
        data: body ? JSON.stringify(body) : undefined,
        timeout: 15000,
        onload: (res) => {
          if (res.status >= 200 && res.status < 300) {
            try {
              resolve(JSON.parse(res.responseText || '{}'));
            } catch (err) {
              reject(new Error('回傳 JSON 解析失敗'));
            }
          } else {
            let msg = `HTTP ${res.status}`;
            try {
              const errObj = JSON.parse(res.responseText || '{}');
              if (errObj.message) msg += `: ${errObj.message}`;
            } catch (_) {}
            reject(new Error(msg));
          }
        },
        onerror: () => reject(new Error('網路連線失敗')),
        ontimeout: () => reject(new Error('連線逾時'))
      });
    });
  }

  function getTodayTimelineSnapshot() {
    const today = getTodayDateStr();
    const now = Date.now();
    const snap = {};
    for (const [roomId, tl] of Object.entries(timelineStore || {})) {
      if (tl && tl.dateStr === today && tl.updatedAt && now - tl.updatedAt < TIMELINE_TTL_MS) {
        snap[roomId] = structuredCloneSafe(tl);
      }
    }
    return snap;
  }

  function mergeTimelineStore(localTl, remoteTl) {
    const today = getTodayDateStr();
    const now = Date.now();
    const merged = {};
    const roomIds = new Set([
      ...Object.keys(localTl || {}),
      ...Object.keys(remoteTl || {})
    ]);

    for (const roomId of roomIds) {
      const l = localTl && localTl[roomId];
      const r = remoteTl && remoteTl[roomId];
      const lValid = l && l.dateStr === today && l.updatedAt && now - l.updatedAt < TIMELINE_TTL_MS;
      const rValid = r && r.dateStr === today && r.updatedAt && now - r.updatedAt < TIMELINE_TTL_MS;

      if (!lValid && !rValid) continue;
      if (lValid && !rValid) {
        merged[roomId] = structuredCloneSafe(l);
        continue;
      }
      if (!lValid && rValid) {
        merged[roomId] = structuredCloneSafe(r);
        continue;
      }

      // 兩邊皆為今日有效紀錄：若不同診次（例如本機已進入晚診、雲端還是早診），保留較新的那方
      if (l.sessionPeriod !== r.sessionPeriod) {
        merged[roomId] = structuredCloneSafe((l.updatedAt || 0) >= (r.updatedAt || 0) ? l : r);
        continue;
      }

      // 同日同診段：依號碼與過號標記合併去重，優先保留 startKnown=true 與較早的絕對叫號時間 ts
      const evtMap = new Map();
      const upsertEvt = (ev) => {
        if (!ev || !Number.isFinite(ev.num) || ev.num <= 0 || !Number.isFinite(ev.ts)) return;
        const key = `${ev.num}_${ev.isLateReturn ? 'L' : 'N'}`;
        const prev = evtMap.get(key);
        if (!prev) {
          evtMap.set(key, structuredCloneSafe(ev));
          return;
        }
        const prevKnown = prev.startKnown !== false && !prev.isInitialSeed;
        const evKnown = ev.startKnown !== false && !ev.isInitialSeed;
        if (evKnown && !prevKnown) {
          evtMap.set(key, {
            ...structuredCloneSafe(ev),
            durationSec: ev.durationSec ?? prev.durationSec ?? null
          });
        } else if (evKnown === prevKnown && ev.ts < prev.ts) {
          evtMap.set(key, {
            ...structuredCloneSafe(ev),
            durationSec: ev.durationSec ?? prev.durationSec ?? null
          });
        } else if (prev.durationSec == null && ev.durationSec != null) {
          prev.durationSec = ev.durationSec;
        }
      };

      (r.events || []).forEach(upsertEvt);
      (l.events || []).forEach(upsertEvt);

      const events = Array.from(evtMap.values())
        .sort((a, b) => a.ts - b.ts)
        .slice(-100);

      // 合併過號列表（排除已在事件中過號回診的號碼）
      const returnedSet = new Set(events.filter((e) => e.isLateReturn).map((e) => e.num));
      const lateMap = new Map();
      for (const item of [...normalizeLateList(r.lateList, r.updatedAt || now), ...normalizeLateList(l.lateList, l.updatedAt || now)]) {
        if (!returnedSet.has(item.num)) {
          const ex = lateMap.get(item.num);
          if (!ex || item.addedAt < ex.addedAt) lateMap.set(item.num, item);
        }
      }

      const highWaterMark = events.reduce(
        (m, e) => (e.isLateReturn ? m : Math.max(m, e.num)),
        Math.max(l.highWaterMark ?? -1, r.highWaterMark ?? -1)
      );

      merged[roomId] = {
        dateStr: today,
        dayKey: l.dayKey || r.dayKey || getDayKey(new Date(now)),
        sessionPeriod: l.sessionPeriod,
        isClosed: Boolean((l.updatedAt || 0) >= (r.updatedAt || 0) ? l.isClosed : r.isClosed),
        autoClosed: Boolean((l.updatedAt || 0) >= (r.updatedAt || 0) ? l.autoClosed : r.autoClosed),
        highWaterMark: highWaterMark >= 0 ? highWaterMark : null,
        lateList: Array.from(lateMap.values()).sort((a, b) => a.num - b.num),
        events,
        updatedAt: Math.max(l.updatedAt || 0, r.updatedAt || 0)
      };
    }
    return merged;
  }

  function syncSessionStartFromTimeline(roomId) {
    const tl = timelineStore[roomId];
    const sess = sessionStats[roomId];
    if (!tl || !sess || !tl.events || !tl.events.length) return;
    const lastEvt = tl.events[tl.events.length - 1];
    if (lastEvt && sess.lastNum === lastEvt.num) {
      sess.lastChangeTs = lastEvt.ts;
      sess.lastWasLateReturn = Boolean(lastEvt.isLateReturn);
    }
  }

  function updateCloudStatusUI(text) {
    cloudConfig.lastSyncStatus = text;
    const el = document.getElementById('mpvr-cloud-status');
    if (el) el.textContent = text;
  }

  async function syncWithGist({ createIfMissing = false, silent = false } = {}) {
    if (cloudSyncInFlight) return;
    const token = (cloudConfig.token || '').trim();
    const gistId = (cloudConfig.gistId || '').trim();
    const filename = (cloudConfig.filename || 'mainpi-stats.json').trim() || 'mainpi-stats.json';

    if (!token) {
      if (!silent) updateCloudStatusUI('⚠️ 請先填入 GitHub Token（僅需 gist 權限）');
      return;
    }

    cloudSyncInFlight = true;
    if (!silent) updateCloudStatusUI('☁️ 同步中...');

    try {
      if (!gistId) {
        if (!createIfMissing) {
          if (!silent) updateCloudStatusUI('⚠️ 請填入 Gist ID 或點擊「建立並同步」');
          return;
        }
        const created = await gmRequestJson({
          method: 'POST',
          url: 'https://api.github.com/gists',
          token,
          body: {
            description: 'Mainpi 看診進度語音報號助手 - 歷史看診速度模型備份',
            public: false,
            files: {
              [filename]: {
                content: JSON.stringify(
                  {
                    schemaVersion: 4,
                    updatedAt: Date.now(),
                    historyStats,
                    timelineStore: getTodayTimelineSnapshot()
                  },
                  null,
                  2
                )
              }
            }
          }
        });
        cloudConfig.gistId = created.id || '';
        cloudConfig.lastSyncAt = Date.now();
        saveCloudConfig();
        const gistInput = document.getElementById('mpvr-gist-id');
        if (gistInput) gistInput.value = cloudConfig.gistId;
        updateCloudStatusUI(`✅ 已建立私密 Gist（${formatTimeHM(Date.now())}）`);
        if (!silent) addLog('已建立雲端私密 Gist 並完成首次備份', 'info');
        return;
      }

      const remoteGist = await gmRequestJson({
        method: 'GET',
        url: `https://api.github.com/gists/${encodeURIComponent(gistId)}`,
        token
      });

      const fileObj = remoteGist.files && remoteGist.files[filename];
      if (fileObj && fileObj.content) {
        try {
          const parsed = JSON.parse(fileObj.content);
          const remoteStats = parsed && parsed.historyStats ? parsed.historyStats : parsed;
          if (remoteStats && typeof remoteStats === 'object') {
            historyStats = mergeHistoryStats(historyStats, remoteStats);
            saveHistoryStats(true);
          }
          if (parsed && parsed.timelineStore && typeof parsed.timelineStore === 'object') {
            timelineStore = mergeTimelineStore(timelineStore, parsed.timelineStore);
            saveTimelineStore(true);
            // 同步更新各診間 session 起點為合併後的絕對叫號時間戳
            discoveredRooms.forEach((r) => syncSessionStartFromTimeline(r.id));
          }
          updateRoomBadges();
          renderTimelineChart(true);
          updateTabTitleAndFavicon();
          updatePipWindow();
        } catch (parseErr) {
          console.warn('[MPVR] 雲端 Gist 內容非有效 JSON:', parseErr);
        }
      }

      await gmRequestJson({
        method: 'PATCH',
        url: `https://api.github.com/gists/${encodeURIComponent(gistId)}`,
        token,
        body: {
          files: {
            [filename]: {
              content: JSON.stringify(
                {
                  schemaVersion: 4,
                  updatedAt: Date.now(),
                  historyStats,
                  timelineStore: getTodayTimelineSnapshot()
                },
                null,
                2
              )
            }
          }
        }
      });

      cloudConfig.lastSyncAt = Date.now();
      saveCloudConfig();
      updateCloudStatusUI(`✅ 已同步（${formatTimeHM(Date.now())}）`);
      if (!silent) addLog('歷史模型已與 GitHub Gist 完成雙向同步', 'info');
    } catch (err) {
      updateCloudStatusUI(`❌ 同步失敗：${err.message}`);
      if (!silent) addLog(`雲端同步失敗：${err.message}`, 'warn');
    } finally {
      cloudSyncInFlight = false;
    }
  }

  function scheduleCloudAutoSync() {
    if (!cloudConfig.autoSync || !cloudConfig.token || !cloudConfig.gistId) return;
    if (cloudSyncTimer) clearTimeout(cloudSyncTimer);
    cloudSyncTimer = setTimeout(() => {
      syncWithGist({ createIfMissing: false, silent: true });
    }, CLOUD_SYNC_DEBOUNCE_MS);
  }

  function exportHistoryJson() {
    const payload = {
      schemaVersion: 4,
      clinicId: CLINIC_ID,
      exportedAt: new Date().toISOString(),
      historyStats,
      timelineStore: getTodayTimelineSnapshot()
    };
    const blob = new Blob([JSON.stringify(payload, null, 2)], { type: 'application/json' });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = `mainpi-stats-${CLINIC_ID}-${getTodayDateStr()}.json`;
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(() => URL.revokeObjectURL(url), 1000);
    addLog('已匯出歷史模型與今日時間軸 JSON 備份檔（v4）', 'info');
  }

  function importHistoryJsonFile(file) {
    if (!file) return;
    const reader = new FileReader();
    reader.onload = () => {
      try {
        const parsed = JSON.parse(String(reader.result || '{}'));
        const imported = parsed && parsed.historyStats ? parsed.historyStats : parsed;
        if (!imported || typeof imported !== 'object') {
          throw new Error('JSON 格式不符');
        }
        historyStats = mergeHistoryStats(historyStats, imported);
        saveHistoryStats(true);
        if (parsed && parsed.timelineStore && typeof parsed.timelineStore === 'object') {
          timelineStore = mergeTimelineStore(timelineStore, parsed.timelineStore);
          saveTimelineStore(true);
          discoveredRooms.forEach((r) => syncSessionStartFromTimeline(r.id));
        }
        updateRoomBadges();
        renderTimelineChart(true);
        addLog('已成功匯入並合併歷史模型與時間軸 JSON', 'info');
        scheduleCloudAutoSync();
      } catch (err) {
        alert(`匯入失敗：${err.message}`);
      }
    };
    reader.readAsText(file);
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

  // ---------- Timeline, Session Period & Edge-Case Guards ----------
  function getRoomSlotInfo(roomId) {
    const tl = timelineStore[roomId];
    const dayKey = (tl && tl.dayKey) || getDayKey(new Date());
    const period =
      tl && tl.sessionPeriod && PERIOD_LABELS[tl.sessionPeriod]
        ? tl.sessionPeriod
        : inferPeriodFromHour(new Date());
    return {
      dayKey,
      period,
      slotKey: `${dayKey}_${period}`,
      slotLabel: `${DAY_LABELS[dayKey] || ''}${PERIOD_LABELS[period] || ''}`,
      periodLabel: PERIOD_LABELS[period] || ''
    };
  }

  function pruneExpiredLateList(tl, nowMs) {
    if (!tl || !Array.isArray(tl.lateList)) return;
    const beforeLen = tl.lateList.length;
    tl.lateList = tl.lateList.filter((item) => nowMs - (item.addedAt || nowMs) < LATE_EXPIRE_MS);
    if (tl.lateList.length !== beforeLen) {
      saveTimelineStore();
    }
  }

  function addLateNumber(tl, num, nowMs) {
    if (!tl.lateList.some((x) => x.num === num)) {
      tl.lateList.push({ num, addedAt: nowMs });
      tl.lateList.sort((a, b) => a.num - b.num);
    }
  }

  function removeLateNumber(tl, num) {
    const idx = tl.lateList.findIndex((x) => x.num === num);
    if (idx !== -1) {
      tl.lateList.splice(idx, 1);
      return true;
    }
    return false;
  }

  function markRoomSessionClosed(roomId, nowMs, options = {}) {
    const tl = timelineStore[roomId];
    if (!tl) return;
    const autoClosed = Boolean(options && options.autoClosed);
    if (!tl.isClosed) {
      const prevEvt = tl.events[tl.events.length - 1];
      if (prevEvt && prevEvt.durationSec === null) {
        if (autoClosed) {
          // 下班忘記歸零 -- 的最後一號不知道實際結束時間，不偽造超長耗時
          prevEvt.durationSec = null;
        } else {
          const dur = Math.max(0, (nowMs - prevEvt.ts) / 1000);
          prevEvt.durationSec = dur <= MAX_VALID_STEP_SEC ? dur : null;
        }
      }
      tl.isClosed = true;
      tl.autoClosed = autoClosed;
      tl.updatedAt = autoClosed && prevEvt ? prevEvt.ts : nowMs;
      saveTimelineStore();
    }
    if (sessionStats[roomId]) {
      sessionStats[roomId].lastNum = null;
      sessionStats[roomId].lastChangeTs = null;
    }
  }

  function checkAutoCloseStaleRoom(room, nowMs) {
    const tl = timelineStore[room.id];
    if (!tl || tl.isClosed || room.lastNum === null) return false;
    const lastEvt = tl.events && tl.events.length ? tl.events[tl.events.length - 1] : null;
    if (!lastEvt) return false;

    const idleMs = nowMs - lastEvt.ts;
    const nowDate = new Date(nowMs);
    const mins = nowDate.getHours() * 60 + nowDate.getMinutes();
    const isAfterClosingHour = mins >= 21 * 60 + 30 || mins < 7 * 60;
    const threshold = isAfterClosingHour ? AUTO_CLOSE_NIGHT_IDLE_MS : AUTO_CLOSE_IDLE_MS;

    if (idleMs >= threshold) {
      markRoomSessionClosed(room.id, nowMs, { autoClosed: true });
      addLog(`${room.speechName}已久無變動，自動推定本診段結束（可能未歸零 --）`, 'info');
      return true;
    }
    return false;
  }

  function ensureRoomTimeline(roomId, currentNum, nowMs) {
    const today = getTodayDateStr();
    const existing = timelineStore[roomId];
    const gapExpired =
      existing && existing.updatedAt && nowMs - existing.updatedAt > MAX_VALID_STEP_SEC * 1000;

    if (!existing || existing.dateStr !== today) {
      timelineStore[roomId] = {
        dateStr: today,
        dayKey: getDayKey(new Date(nowMs)),
        sessionPeriod: inferPeriodFromHour(new Date(nowMs), currentNum),
        isClosed: currentNum === null,
        highWaterMark: currentNum,
        lateList: [],
        events:
          currentNum !== null
            ? [{ num: currentNum, ts: nowMs, isLateReturn: false, isQuickSkip: false, isOutlier: false, isInitialSeed: true, startKnown: false, durationSec: null }]
            : [],
        updatedAt: nowMs
      };
      saveTimelineStore();
      return timelineStore[roomId];
    }

    if (!existing.dayKey) existing.dayKey = getDayKey(new Date(nowMs));
    if (!existing.sessionPeriod) {
      const firstEvt = existing.events.length ? existing.events[0] : null;
      existing.sessionPeriod = inferPeriodFromHour(
        new Date(firstEvt ? firstEvt.ts : nowMs),
        firstEvt ? firstEvt.num : currentNum
      );
    }

    if (currentNum === null) {
      markRoomSessionClosed(roomId, nowMs);
      return existing;
    }

    if (existing.isClosed) {
      // 若為「未歸零 --」造成的自動推定休診，且號碼仍停在同一個舊號碼，保持推定休診不重啟
      const lastEvt = existing.events && existing.events.length ? existing.events[existing.events.length - 1] : null;
      if (existing.autoClosed && lastEvt && lastEvt.num === currentNum) {
        return existing;
      }
      // 由休診（--）或新號碼重新開診，視為新診段開始（換診段號碼一定從頭）
      existing.isClosed = false;
      existing.autoClosed = false;
      existing.sessionPeriod = inferPeriodFromHour(new Date(nowMs), currentNum);
      existing.highWaterMark = currentNum;
      existing.lateList = [];
      existing.events = [
        { num: currentNum, ts: nowMs, isLateReturn: false, isQuickSkip: false, isOutlier: false, isInitialSeed: true, startKnown: false, durationSec: null }
      ];
      existing.updatedAt = nowMs;
      saveTimelineStore();
      return existing;
    }

    if (gapExpired && existing.highWaterMark !== null && currentNum < existing.highWaterMark) {
      existing.sessionPeriod = inferPeriodFromHour(new Date(nowMs), currentNum);
    }

    const lastEvt = existing.events[existing.events.length - 1];
    if (!lastEvt) {
      existing.events.push({
        num: currentNum,
        ts: nowMs,
        isLateReturn: false,
        isQuickSkip: false,
        isOutlier: false,
        isInitialSeed: true,
        startKnown: false,
        durationSec: null
      });
      existing.highWaterMark = currentNum;
      existing.updatedAt = nowMs;
      saveTimelineStore();
    } else if (lastEvt.num !== currentNum) {
      recordTimelineEvent(roomId, currentNum, nowMs, { fromReload: true });
    }
    return existing;
  }

  function recordTimelineEvent(roomId, newNum, nowMs, options = {}) {
    const fromReload = Boolean(options && (options.fromReload || options.fromThrottled));
    if (newNum === null) {
      markRoomSessionClosed(roomId, nowMs);
      return { isLateReturn: false, prevWasQuickSkip: false, isMisclickUndo: false, advancedNormalBy: 0 };
    }

    const today = getTodayDateStr();
    const existing = timelineStore[roomId];

    // 若原本為休診狀態（--），現在出現有效號碼代表新診段開診
    if (!existing || existing.dateStr !== today || existing.isClosed) {
      timelineStore[roomId] = {
        dateStr: today,
        dayKey: getDayKey(new Date(nowMs)),
        sessionPeriod: inferPeriodFromHour(new Date(nowMs), newNum),
        isClosed: false,
        highWaterMark: newNum,
        lateList: [],
        events: [{ num: newNum, ts: nowMs, isLateReturn: false, isQuickSkip: false, isOutlier: false, durationSec: null }],
        updatedAt: nowMs
      };
      saveTimelineStore();
      return { isLateReturn: false, prevWasQuickSkip: false, isMisclickUndo: false, advancedNormalBy: 0 };
    }

    const tl = existing;
    const prevEvt = tl.events[tl.events.length - 1];
    if (prevEvt && prevEvt.num === newNum) {
      return { isLateReturn: false, prevWasQuickSkip: false, isMisclickUndo: false, advancedNormalBy: 0 };
    }

    const gapSec = prevEvt ? Math.max(0, (nowMs - prevEvt.ts) / 1000) : 0;

    // 邊界防護 #2：護士誤按前進 1 號後 12 秒內立刻退回（例如 45 -> 46 -> 45）
    const prevPrevEvt = tl.events.length >= 2 ? tl.events[tl.events.length - 2] : null;
    if (
      !fromReload &&
      prevEvt &&
      prevPrevEvt &&
      !prevEvt.isLateReturn &&
      prevEvt.num === prevPrevEvt.num + 1 &&
      newNum === prevPrevEvt.num &&
      gapSec <= MISCLICK_UNDO_SEC
    ) {
      tl.events.pop(); // 移除誤按的那筆 46
      prevPrevEvt.durationSec = null; // 45 恢復為進行中
      prevPrevEvt.isQuickSkip = false;
      removeLateNumber(tl, prevPrevEvt.num);
      tl.highWaterMark = tl.events.reduce(
        (m, e) => (e.isLateReturn ? m : Math.max(m, e.num)),
        newNum
      );
      tl.updatedAt = nowMs;
      saveTimelineStore();
      addLog(`偵測到誤按退號（#${prevEvt.num} → #${newNum}），已自動修正`, 'info');
      return { isLateReturn: false, prevWasQuickSkip: false, isMisclickUndo: true, advancedNormalBy: 0 };
    }

    let prevWasQuickSkip = false;
    const prevWasInitialSeed = Boolean(prevEvt && (prevEvt.isInitialSeed || prevEvt.startKnown === false));
    const actualDurationSec = prevEvt ? Math.max(0, (nowMs - prevEvt.ts) / 1000) : null;

    if (prevEvt && prevEvt.durationSec === null) {
      if (fromReload || prevWasInitialSeed) {
        // 重整期間或剛開頁時起點未知的號碼：不偽造耗時、不誤判為迅速過號
        prevEvt.durationSec = null;
      } else {
        prevEvt.durationSec = gapSec <= MAX_VALID_STEP_SEC ? gapSec : null;

        if (
          !prevEvt.isLateReturn &&
          gapSec > 0 &&
          gapSec <= QUICK_SKIP_SEC &&
          newNum > prevEvt.num
        ) {
          prevEvt.isQuickSkip = true;
          prevWasQuickSkip = true;
          addLateNumber(tl, prevEvt.num, nowMs);
        }
      }
    }

    let isLateReturn = false;
    let advancedNormalBy = 0;

    if (tl.highWaterMark === null) {
      tl.highWaterMark = newNum;
      tl.sessionPeriod = inferPeriodFromHour(new Date(nowMs), newNum);
    } else if (newNum < tl.highWaterMark) {
      // 換診段開診時號碼會從頭起算（例如 84 -> 1 或 260 -> 201）：
      // 僅在「已中斷 > 45 分鐘」或「處於早/午/晚診開診交界時段且號碼歸回前 5 號」時才判定換診，
      // 避免正常看診中途較前面的過號（如 #8）回診被誤判成換診重設！
      const nowDate = new Date(nowMs);
      const mins = nowDate.getHours() * 60 + nowDate.getMinutes();
      const inHandoffWindow =
        (mins >= 7 * 60 + 30 && mins <= 9 * 60) ||
        (mins >= 14 * 60 + 45 && mins <= 15 * 60 + 30) ||
        (mins >= 18 * 60 + 15 && mins <= 19 * 60 + 45);
      const newPosInBlock = ((newNum - 1) % 100) + 1;
      const highPosInBlock = ((tl.highWaterMark - 1) % 100) + 1;
      const looksLikeSessionReset =
        gapSec > MAX_VALID_STEP_SEC ||
        (inHandoffWindow && highPosInBlock >= 30 && newPosInBlock <= 5);

      if (looksLikeSessionReset) {
        tl.sessionPeriod = inferPeriodFromHour(new Date(nowMs), newNum);
        tl.highWaterMark = newNum;
        tl.lateList = [];
        tl.events = [];
      } else {
        isLateReturn = true;
        removeLateNumber(tl, newNum);
      }
    } else if (newNum > tl.highWaterMark) {
      if (gapSec > MAX_VALID_STEP_SEC) {
        tl.sessionPeriod = inferPeriodFromHour(new Date(nowMs), newNum);
      }
      advancedNormalBy = newNum - tl.highWaterMark;
      if (!fromReload && advancedNormalBy > 1 && advancedNormalBy <= 15) {
        for (let skipped = tl.highWaterMark + 1; skipped < newNum; skipped++) {
          addLateNumber(tl, skipped, nowMs);
        }
      }
      tl.highWaterMark = newNum;
    }

    tl.events.push({
      num: newNum,
      ts: nowMs,
      isLateReturn,
      isQuickSkip: false,
      isOutlier: false,
      isInitialSeed: fromReload,
      startKnown: !fromReload,
      durationSec: null
    });

    if (tl.events.length > 100) {
      tl.events.shift();
    }
    tl.updatedAt = nowMs;
    saveTimelineStore();

    return {
      isLateReturn,
      prevWasQuickSkip,
      prevWasInitialSeed,
      actualDurationSec,
      isMisclickUndo: false,
      advancedNormalBy
    };
  }

  // ---------- Dynamic ETA Prediction Engine (3-Tier Day×Period + Outlier Filter) ----------
  function ensureRoomSessionStats(roomId, currentNum, nowMs) {
    if (!sessionStats[roomId]) {
      // 以叫號時間軸中的絕對時間戳作為該號起點，避免重整頁面後誤用重整時間當起點
      const tl = timelineStore[roomId];
      const lastEvt = tl && tl.events && tl.events.length ? tl.events[tl.events.length - 1] : null;
      const startTs =
        lastEvt && lastEvt.num === currentNum
          ? lastEvt.ts
          : currentNum !== null
            ? nowMs
            : null;
      sessionStats[roomId] = {
        lastNum: currentNum,
        lastChangeTs: startTs,
        lastWasLateReturn: Boolean(lastEvt && lastEvt.num === currentNum && lastEvt.isLateReturn),
        samples: [],
        normalSamples: [],
        recentSteps: [],
        pendingPredictions: {},
        predictionErrors: [],
        lateChecks: 0,
        lateHits: 0,
        ewmaNormalSec: null,
        ewmaEffectiveSec: null,
        sessionLateProb: null
      };
    }
    return sessionStats[roomId];
  }

  function createEmptyBucket() {
    return {
      normalSec: null,
      effectiveSecPerNum: null,
      lateInsertProb: DEFAULT_LATE_SLOT_PROB,
      skipRate: DEFAULT_SKIP_RATE,
      macroSecPerNum: null,
      macroSamples: 0,
      totalSamples: 0,
      recentBaseSamples: [],
      updatedAt: null
    };
  }

  function updateHistoryMacroAndSkip(bucket, { macroSecPerNum, skipRate, nowMs }) {
    if (macroSecPerNum !== null && Number.isFinite(macroSecPerNum)) {
      const mCount = Number(bucket.macroSamples) || 0;
      const alphaM = mCount < 6 ? 0.35 : 0.18;
      bucket.macroSecPerNum =
        bucket.macroSecPerNum == null
          ? macroSecPerNum
          : alphaM * macroSecPerNum + (1 - alphaM) * bucket.macroSecPerNum;
      bucket.macroSamples = mCount + 1;
    }
    if (skipRate !== null && Number.isFinite(skipRate)) {
      const alphaS = (bucket.totalSamples || 0) < 10 ? 0.25 : 0.15;
      bucket.skipRate = clamp(
        alphaS * skipRate + (1 - alphaS) * (bucket.skipRate ?? DEFAULT_SKIP_RATE),
        0.0,
        0.5
      );
    }
    bucket.updatedAt = nowMs;
  }

  function recordMacroAndBacktest(roomId, newNum, deltaSec, advancedNormalBy, skippedCount, isOutlier, nowMs) {
    const sess = sessionStats[roomId];
    if (!sess) return;

    // 1. 回測檢查：若先前曾預測過 newNum 的到號時刻，結算絕對誤差
    if (sess.pendingPredictions && sess.pendingPredictions[newNum]) {
      const snap = sess.pendingPredictions[newNum];
      const absErrSec = Math.abs(nowMs - snap.predictedTs) / 1000;
      if (absErrSec <= 3600) {
        sess.predictionErrors.push(absErrSec);
        if (sess.predictionErrors.length > 15) sess.predictionErrors.shift();
      }
      delete sess.pendingPredictions[newNum];
    }
    // 清理已經過去的舊預測快照
    for (const k of Object.keys(sess.pendingPredictions || {})) {
      if (Number(k) < newNum) delete sess.pendingPredictions[k];
    }

    // 2. 寫入 E2E 宏觀滑動視窗（包含 0 秒跳號、正常號與插過號耗時，只排除極端 >45 分休診）
    if (advancedNormalBy > 0 && advancedNormalBy <= MAX_VALID_JUMP && deltaSec > 0 && deltaSec <= MAX_VALID_STEP_SEC) {
      sess.recentSteps.push({
        advanced: advancedNormalBy,
        skipped: Math.max(0, Math.min(advancedNormalBy, skippedCount)),
        wallSec: deltaSec,
        isOutlier: Boolean(isOutlier)
      });
      if (sess.recentSteps.length > 20) sess.recentSteps.shift();

      const validSteps = sess.recentSteps.filter((st) => !st.isOutlier);
      const totalAdv = validSteps.reduce((s, st) => s + st.advanced, 0);
      const totalWall = validSteps.reduce((s, st) => s + st.wallSec, 0);
      const totalSkip = validSteps.reduce((s, st) => s + st.skipped, 0);

      if (totalAdv >= 4 && totalWall >= MIN_VALID_CONSULT_SEC) {
        const macroSecPerNum = totalWall / totalAdv;
        const skipRate = clamp(totalSkip / totalAdv, 0, 0.5);
        const slotInfo = getRoomSlotInfo(roomId);
        const hist = historyStats[roomId] || { ...createEmptyBucket(), periods: {}, slots: {} };
        hist.periods = hist.periods || {};
        hist.slots = hist.slots || {};
        const periodHist = hist.periods[slotInfo.period] || createEmptyBucket();
        const slotHist = hist.slots[slotInfo.slotKey] || createEmptyBucket();

        const mPayload = { macroSecPerNum, skipRate, nowMs };
        updateHistoryMacroAndSkip(hist, mPayload);
        updateHistoryMacroAndSkip(periodHist, mPayload);
        updateHistoryMacroAndSkip(slotHist, mPayload);

        hist.periods[slotInfo.period] = periodHist;
        hist.slots[slotInfo.slotKey] = slotHist;
        historyStats[roomId] = hist;
        saveHistoryStats();
      }
    }

    // 3. 拍下對未來 +3 號與 +5 號的預測時刻，供後續自動回測誤差
    const pace = getRoomPaceSummary(roomId);
    if (pace && pace.ready && pace.avgSecPerNum > 0) {
      for (const offset of [3, 5]) {
        const target = newNum + offset;
        if (!sess.pendingPredictions[target]) {
          sess.pendingPredictions[target] = {
            predictedTs: nowMs + offset * pace.avgSecPerNum * 1000,
            createdAt: nowMs
          };
        }
      }
    }
  }

  function updateHistoryBucket(bucket, { secPerNum, inferredNormalSec, lateSignal, nowMs }) {
    const alphaHist = (bucket.totalSamples || 0) < 8 ? 0.3 : 0.15;
    bucket.effectiveSecPerNum =
      bucket.effectiveSecPerNum === null
        ? secPerNum
        : alphaHist * secPerNum + (1 - alphaHist) * bucket.effectiveSecPerNum;

    bucket.normalSec =
      bucket.normalSec === null
        ? inferredNormalSec
        : alphaHist * inferredNormalSec + (1 - alphaHist) * bucket.normalSec;

    if (lateSignal !== null) {
      const probAlpha = (bucket.totalSamples || 0) < 10 ? 0.25 : 0.12;
      bucket.lateInsertProb = clamp(
        probAlpha * lateSignal + (1 - probAlpha) * (bucket.lateInsertProb ?? DEFAULT_LATE_SLOT_PROB),
        0.05,
        0.95
      );
    }

    bucket.recentBaseSamples = [...(bucket.recentBaseSamples || []), inferredNormalSec].slice(-25);
    bucket.totalSamples = (bucket.totalSamples || 0) + 1;
    bucket.updatedAt = nowMs;
  }

  function computeLowerMedian(arr) {
    if (!arr || !arr.length) return null;
    const sorted = [...arr].sort((a, b) => a - b);
    const cutoff = Math.max(1, Math.ceil(sorted.length * 0.6));
    const sub = sorted.slice(0, cutoff);
    const mid = Math.floor(sub.length / 2);
    return sub.length % 2 === 1 ? sub[mid] : (sub[mid - 1] + sub[mid]) / 2;
  }

  function recordTimingObservation(roomId, oldNum, newNum, nowMs, tlInfo, options = {}) {
    const sess = ensureRoomSessionStats(roomId, oldNum, nowMs);

    if (
      options.fromThrottled ||
      (tlInfo && tlInfo.isMisclickUndo) ||
      oldNum === null ||
      newNum === null ||
      sess.lastChangeTs === null
    ) {
      sess.lastNum = newNum;
      if (!(tlInfo && tlInfo.isMisclickUndo)) {
        sess.lastChangeTs = nowMs;
      }
      sess.lastWasLateReturn = Boolean(tlInfo && tlInfo.isLateReturn);
      return;
    }

    // 直接採用叫號時間軸算出的絕對時間差（避免相對計時在重整後失真）
    const deltaSec =
      tlInfo && typeof tlInfo.actualDurationSec === 'number'
        ? tlInfo.actualDurationSec
        : (nowMs - sess.lastChangeTs) / 1000;
    const prevWasLate = sess.lastWasLateReturn;
    const currIsLate = Boolean(tlInfo && tlInfo.isLateReturn);
    const prevWasQuickSkip = Boolean(tlInfo && tlInfo.prevWasQuickSkip);
    const prevWasInitialSeed = Boolean(tlInfo && tlInfo.prevWasInitialSeed);
    const advancedNormalBy = tlInfo ? tlInfo.advancedNormalBy : newNum - oldNum;

    sess.lastNum = newNum;
    sess.lastChangeTs = nowMs;
    sess.lastWasLateReturn = currIsLate;

    // 剛開頁當下看到的第一號因不知先前已看多久，不把半截殘餘時間拿去訓練模型
    if (prevWasInitialSeed || deltaSec > MAX_VALID_STEP_SEC) {
      return;
    }

    // 即使本次是 30 秒內瞬間跳過（prevWasQuickSkip），也要計入 E2E 宏觀視窗與跳號率！
    if (prevWasQuickSkip || deltaSec < MIN_VALID_CONSULT_SEC) {
      if (advancedNormalBy > 0) {
        const skippedInStep = prevWasQuickSkip ? Math.max(1, advancedNormalBy) : Math.max(0, advancedNormalBy - 1);
        recordMacroAndBacktest(roomId, newNum, deltaSec, advancedNormalBy, skippedInStep, false, nowMs);
      }
      return;
    }

    const slotInfo = getRoomSlotInfo(roomId);
    const hist = historyStats[roomId] || { ...createEmptyBucket(), periods: {}, slots: {} };
    hist.periods = hist.periods || {};
    hist.slots = hist.slots || {};
    const periodHist = hist.periods[slotInfo.period] || createEmptyBucket();
    const slotHist = hist.slots[slotInfo.slotKey] || createEmptyBucket();

    const refPool = [
      ...(slotHist.recentBaseSamples || []),
      ...(periodHist.recentBaseSamples || []),
      ...(hist.recentBaseSamples || []),
      ...sess.normalSamples
    ];
    const baseRef =
      sess.ewmaNormalSec ||
      computeLowerMedian(refPool) ||
      slotHist.normalSec ||
      periodHist.normalSec ||
      hist.normalSec ||
      null;

    // 邊界防護 #6：醫師暫離／異常長耗時離群值過濾
    const effectiveSteps = prevWasLate || currIsLate ? 1 : Math.max(1, advancedNormalBy);
    const perStepSec = deltaSec / effectiveSteps;
    const hasBaseline = baseRef !== null && (sess.samples.length >= 2 || hist.totalSamples >= 2);
    if (
      perStepSec > OUTLIER_ABS_SEC ||
      (hasBaseline && perStepSec > baseRef * OUTLIER_RATIO)
    ) {
      const tl = timelineStore[roomId];
      if (tl && tl.events.length >= 2) {
        tl.events[tl.events.length - 2].isOutlier = true;
        saveTimelineStore();
      }
      if (advancedNormalBy > 0) {
        recordMacroAndBacktest(roomId, newNum, deltaSec, advancedNormalBy, Math.max(0, advancedNormalBy - 1), true, nowMs);
      }
      return;
    }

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

      let lateSignal = null;
      if (currIsLate) {
        sess.lateChecks += 1;
        sess.lateHits += 1;
        const rawSlotProb = clamp((sess.lateHits / sess.lateChecks) * 2, 0.05, 1.0);
        sess.sessionLateProb =
          sess.sessionLateProb === null
            ? rawSlotProb
            : 0.35 * rawSlotProb + 0.65 * sess.sessionLateProb;
        lateSignal = 1.0;
      }

      const payload = { secPerNum: singlePatientSec, inferredNormalSec: singlePatientSec, lateSignal, nowMs };
      updateHistoryBucket(hist, payload);
      updateHistoryBucket(periodHist, payload);
      updateHistoryBucket(slotHist, payload);

      hist.periods[slotInfo.period] = periodHist;
      hist.slots[slotInfo.slotKey] = slotHist;
      historyStats[roomId] = hist;
      saveHistoryStats();
      scheduleCloudAutoSync();
      return;
    }

    // 情況 B：一般正常號正向推進
    const deltaNum = advancedNormalBy;
    if (deltaNum <= 0 || deltaNum > MAX_VALID_JUMP) return;

    const effectiveBase = baseRef || deltaSec;
    // 修正直接跳號（例如 34 -> 36，中間 35 號無人直接跳過）：
    // 若 deltaSec 落在單人合理耗時內（< 基準 × 1.65，或無基準時 < 5 分鐘），代表這段時間只看了 1 人，
    // 不可將單人耗時除以 deltaNum 而人為拉低均速！
    const isDirectSkipSinglePatient =
      deltaNum > 1 &&
      (baseRef ? deltaSec < baseRef * LATE_INSERT_RATIO_MIN : deltaSec < 300);

    const secPerNum = isDirectSkipSinglePatient ? deltaSec : deltaSec / deltaNum;
    let inferredNormalSec = secPerNum;
    let isLikelyLateInsert = false;
    let lateSignal = null;

    if (deltaNum === 1 && effectiveBase > 0 && (sess.samples.length >= 1 || hist.totalSamples >= 1)) {
      const ratio = deltaSec / effectiveBase;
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

      lateSignal = isLikelyLateInsert ? 1.0 : 0.0;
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

    const payload = { secPerNum, inferredNormalSec, lateSignal, nowMs };
    updateHistoryBucket(hist, payload);
    updateHistoryBucket(periodHist, payload);
    updateHistoryBucket(slotHist, payload);

    hist.periods[slotInfo.period] = periodHist;
    hist.slots[slotInfo.slotKey] = slotHist;
    historyStats[roomId] = hist;
    saveHistoryStats();
    // 同步記錄 E2E 宏觀推進與自動回測誤差
    const skippedInStep = isDirectSkipSinglePatient ? Math.max(0, deltaNum - 1) : 0;
    recordMacroAndBacktest(roomId, newNum, deltaSec, deltaNum, skippedInStep, false, nowMs);
    scheduleCloudAutoSync();
  }

  function getPriorForSlot(hist, slotInfo) {
    if (!hist) {
      return {
        normalSec: null,
        lateProb: DEFAULT_LATE_SLOT_PROB,
        skipRate: DEFAULT_SKIP_RATE,
        macroSecPerNum: null,
        macroSamples: 0,
        count: 0,
        slotCount: 0
      };
    }

    const sHist = hist.slots && hist.slots[slotInfo.slotKey];
    const pHist = hist.periods && hist.periods[slotInfo.period];
    const sCount = sHist ? sHist.totalSamples || 0 : 0;
    const pCount = pHist ? pHist.totalSamples || 0 : 0;
    const gCount = hist.totalSamples || 0;

    const blendOpt = (a, b, w) => {
      if (a == null && b == null) return null;
      if (a == null) return b;
      if (b == null) return a;
      return w * a + (1 - w) * b;
    };

    // 次層基準：診次 vs 全域
    let periodBaseSec = hist.normalSec || hist.effectiveSecPerNum || null;
    let periodBaseProb = hist.lateInsertProb ?? DEFAULT_LATE_SLOT_PROB;
    let periodBaseSkip = hist.skipRate ?? DEFAULT_SKIP_RATE;
    let periodBaseMacro = hist.macroSecPerNum ?? null;
    let periodBaseMacroSamples = hist.macroSamples || 0;

    if (pCount >= 5 && pHist.normalSec) {
      periodBaseSec = pHist.normalSec;
      periodBaseProb = pHist.lateInsertProb ?? DEFAULT_LATE_SLOT_PROB;
      periodBaseSkip = pHist.skipRate ?? periodBaseSkip;
      periodBaseMacro = pHist.macroSecPerNum ?? periodBaseMacro;
      periodBaseMacroSamples = pHist.macroSamples || periodBaseMacroSamples;
    } else if (pCount > 0 && pHist.normalSec && periodBaseSec) {
      const wp = pCount / 5;
      periodBaseSec = wp * pHist.normalSec + (1 - wp) * periodBaseSec;
      periodBaseProb = wp * (pHist.lateInsertProb ?? DEFAULT_LATE_SLOT_PROB) + (1 - wp) * periodBaseProb;
      periodBaseSkip = blendOpt(pHist.skipRate, periodBaseSkip, wp) ?? DEFAULT_SKIP_RATE;
      periodBaseMacro = blendOpt(pHist.macroSecPerNum, periodBaseMacro, wp);
      periodBaseMacroSamples = Math.max(pHist.macroSamples || 0, periodBaseMacroSamples);
    }

    // 融合星期×診次專屬排班模型
    if (sCount >= 5 && sHist.normalSec) {
      return {
        normalSec: sHist.normalSec,
        lateProb: sHist.lateInsertProb ?? DEFAULT_LATE_SLOT_PROB,
        skipRate: sHist.skipRate ?? periodBaseSkip,
        macroSecPerNum: sHist.macroSecPerNum ?? periodBaseMacro,
        macroSamples: sHist.macroSamples || periodBaseMacroSamples,
        count: sCount,
        slotCount: sCount
      };
    }
    if (sCount > 0 && sHist.normalSec && periodBaseSec) {
      const ws = sCount / 5;
      return {
        normalSec: ws * sHist.normalSec + (1 - ws) * periodBaseSec,
        lateProb: ws * (sHist.lateInsertProb ?? DEFAULT_LATE_SLOT_PROB) + (1 - ws) * periodBaseProb,
        skipRate: blendOpt(sHist.skipRate, periodBaseSkip, ws) ?? DEFAULT_SKIP_RATE,
        macroSecPerNum: blendOpt(sHist.macroSecPerNum, periodBaseMacro, ws),
        macroSamples: Math.max(sHist.macroSamples || 0, periodBaseMacroSamples),
        count: Math.max(sCount, pCount, gCount),
        slotCount: sCount
      };
    }
    return {
      normalSec: periodBaseSec,
      lateProb: periodBaseProb,
      skipRate: periodBaseSkip,
      macroSecPerNum: periodBaseMacro,
      macroSamples: periodBaseMacroSamples,
      count: Math.max(pCount, gCount),
      slotCount: sCount
    };
  }

  function getRoomPaceSummary(roomId) {
    const sess = sessionStats[roomId];
    const hist = historyStats[roomId];
    const slotInfo = getRoomSlotInfo(roomId);
    const prior = getPriorForSlot(hist, slotInfo);

    const sessCount = sess ? sess.samples.length : 0;
    const histCount = hist ? hist.totalSamples || 0 : 0;

    if (sessCount === 0 && !prior.normalSec) {
      return {
        ready: false,
        sessCount: 0,
        histCount: 0,
        ...slotInfo,
        slotHistCount: 0
      };
    }

    // 1. 軌道 A（微觀結構模型：純單人時間 T + 跳號率 s + 過號插隊率 p）
    const priorWeight = prior.normalSec ? Math.min(Math.max(prior.count - sessCount, 1), 4) : 0;
    const sessWeight = sessCount > 0 ? sessCount * 1.5 : 0;

    let normalSec;
    if (sessCount > 0 && priorWeight > 0 && prior.normalSec) {
      normalSec =
        (priorWeight * prior.normalSec + sessWeight * sess.ewmaNormalSec) /
        (priorWeight + sessWeight);
    } else if (sessCount > 0) {
      normalSec = sess.ewmaNormalSec;
    } else {
      normalSec = prior.normalSec;
    }

    let lateSlotProb = prior.lateProb;
    if (sess && sess.sessionLateProb !== null) {
      const wSess = Math.min(sess.lateChecks, 8);
      const wHist = Math.min(prior.count, 4);
      lateSlotProb = (wHist * prior.lateProb + wSess * sess.sessionLateProb) / (wHist + wSess);
    }
    lateSlotProb = clamp(lateSlotProb, 0.05, 0.95);

    // 計算本次 E2E 滑動視窗統計（有效推進號數、E2E 總耗時、跳號率）
    const validSteps = sess && sess.recentSteps ? sess.recentSteps.filter((st) => !st.isOutlier) : [];
    const sessMacroAdv = validSteps.reduce((s, st) => s + st.advanced, 0);
    const sessMacroWall = validSteps.reduce((s, st) => s + st.wallSec, 0);
    const sessMacroSkip = validSteps.reduce((s, st) => s + st.skipped, 0);
    const sessMacroSec = sessMacroAdv >= 3 && sessMacroWall > 0 ? sessMacroWall / sessMacroAdv : null;

    let skipRate = prior.skipRate ?? DEFAULT_SKIP_RATE;
    if (sessMacroAdv >= 3) {
      const sessSkipRate = clamp(sessMacroSkip / sessMacroAdv, 0, 0.5);
      const wSkipSess = Math.min(sessMacroAdv, 15);
      skipRate = (4 * skipRate + wSkipSess * sessSkipRate) / (4 + wSkipSess);
    }
    skipRate = clamp(skipRate, 0, 0.5);

    // 人數守恆微觀均速：每前進 1 號預期實際看診人數 = (1 - s) + 0.5 * p
    const microSecPerNum = normalSec * Math.max(0.45, 1 - skipRate + lateSlotProb * 0.5);

    // 2. 軌道 B（E2E 宏觀實測均速：天然包含跳號、口頭過號插隊與所有現場變數）
    let macroSecPerNum = null;
    if (sessMacroSec !== null && prior.macroSecPerNum !== null) {
      const wP = Math.min(prior.macroSamples || 1, 4);
      const wS = Math.min(sessMacroAdv, 15);
      macroSecPerNum = (wP * prior.macroSecPerNum + wS * sessMacroSec) / (wP + wS);
    } else if (sessMacroSec !== null) {
      macroSecPerNum = sessMacroSec;
    } else if (prior.macroSecPerNum !== null) {
      macroSecPerNum = prior.macroSecPerNum;
    }

    // 3. 雙軌動態融合：推進號數越多，E2E 宏觀實測權重越高（0.45 -> 0.75）
    let avgSecPerNum = microSecPerNum;
    if (macroSecPerNum !== null) {
      const wMacro = sessMacroAdv >= 10 ? 0.75 : sessMacroAdv >= 5 ? 0.6 : 0.45;
      avgSecPerNum = wMacro * macroSecPerNum + (1 - wMacro) * microSecPerNum;
    }

    // 4. 自動回測誤差（MAE，單位：分鐘）
    let maeMin = null;
    if (sess && sess.predictionErrors && sess.predictionErrors.length > 0) {
      const avgErrSec =
        sess.predictionErrors.reduce((a, b) => a + b, 0) / sess.predictionErrors.length;
      maeMin = avgErrSec / 60;
    }

    let paceDeltaPct = null;
    const compareNow = sessMacroSec || (sessCount >= 2 ? sess.ewmaNormalSec : null);
    const compareRef = prior.macroSecPerNum || prior.normalSec;
    if (compareNow && compareRef && prior.count >= 3) {
      paceDeltaPct = Math.round(((compareNow - compareRef) / compareRef) * 100);
    }

    return {
      ready: true,
      ...slotInfo,
      slotHistCount: prior.slotCount,
      source: sessCount > 0 ? (histCount > sessCount ? 'blended' : 'session') : 'history',
      sessCount,
      histCount,
      normalSec,
      microSecPerNum,
      macroSecPerNum,
      avgSecPerNum,
      avgMinPerNum: avgSecPerNum / 60,
      skipRate,
      skipRatePct: Math.round(skipRate * 100),
      lateSlotProb,
      lateSlotProbPct: Math.round(lateSlotProb * 100),
      maeMin,
      paceDeltaPct
    };
  }

  function formatPaceDeltaBadge(paceDeltaPct) {
    if (paceDeltaPct === null || paceDeltaPct === undefined) return '';
    if (paceDeltaPct <= -10) {
      return `<span class="mpvr-pace-badge fast">🟢 比平常快 ${Math.abs(paceDeltaPct)}%</span>`;
    }
    if (paceDeltaPct >= 10) {
      return `<span class="mpvr-pace-badge slow">🔴 比平常慢 ${paceDeltaPct}%</span>`;
    }
    return `<span class="mpvr-pace-badge normal">⚪ 節奏與平常相近</span>`;
  }

  function getCommuteMin() {
    const parsed = parseInt(config.commuteMin, 10);
    return Number.isFinite(parsed) ? clamp(parsed, 0, 180) : 0;
  }

  function predictWaitTime(roomId, remainingNums) {
    if (remainingNums <= 0) return null;
    const pace = getRoomPaceSummary(roomId);
    if (!pace.ready) return pace;

    const nowMs = Date.now();
    const tl = timelineStore[roomId];
    const activeLateCount = tl && Array.isArray(tl.lateList) ? tl.lateList.length : 0;

    // 1. 條件剩餘時間修正：若目前這一號起點已知，扣減已看診時間（最多扣減單人基準 75%，保留尾端不確定性）
    let elapsedCreditSec = 0;
    const lastEvt = tl && Array.isArray(tl.events) && tl.events.length ? tl.events[tl.events.length - 1] : null;
    if (lastEvt && !tl.isClosed && lastEvt.startKnown !== false && !lastEvt.isInitialSeed) {
      const elapsedSec = Math.max(0, (nowMs - lastEvt.ts) / 1000);
      if (elapsedSec <= MAX_VALID_STEP_SEC) {
        elapsedCreditSec = clamp(elapsedSec, 0, pace.normalSec * 0.75);
      }
    }

    // 2. 過號佇列耦合：結合實際待補過號人數與未來預期跳號數，避免無過號時保守上限過度膨脹
    const theoreticalMaxSlots = Math.ceil(remainingNums / 2);
    const futureExpectedSkips = Math.ceil(remainingNums * pace.skipRate);
    const potentialLatePool = activeLateCount + futureExpectedSkips;
    const maxLateSlots = Math.min(
      theoreticalMaxSlots,
      Math.max(activeLateCount > 0 ? 1 : 0, potentialLatePool)
    );

    // 若現場累積 >= 3 位過號待補，對預期時間微幅反映排隊壓力
    const queuePressureFactor =
      activeLateCount >= 3 ? Math.min(1.18, 1 + (activeLateCount - 2) * 0.03) : 1.0;

    const rawExpectedSec = remainingNums * pace.avgSecPerNum * queuePressureFactor - elapsedCreditSec;
    const expectedSec = Math.max(20, rawExpectedSec);

    // 樂觀下限：考量跳號率、無額外過號插隊，並扣減已進行時間
    const rawMinSec = Math.max(
      15,
      remainingNums * pace.normalSec * Math.max(0.5, 1 - pace.skipRate) - elapsedCreditSec
    );
    // 保守上限：假設最多插滿 maxLateSlots 位過號（並扣減一半已進行時間）
    const rawMaxSec = Math.max(
      expectedSec,
      (remainingNums * Math.max(0.6, 1 - pace.skipRate * 0.5) + maxLateSlots) * pace.normalSec -
        elapsedCreditSec * 0.5
    );

    const minSec = Math.min(expectedSec, rawMinSec);
    const maxSec = Math.max(expectedSec, rawMaxSec);
    const etaTs = nowMs + expectedSec * 1000;
    const commuteMin = getCommuteMin();
    const leaveTs = commuteMin > 0 ? etaTs - commuteMin * 60 * 1000 : null;
    const leaveInMin = leaveTs !== null ? Math.round((leaveTs - nowMs) / 60000) : null;

    return {
      ...pace,
      activeLateCount,
      elapsedCreditSec,
      maxLateSlots,
      minSec,
      expectedSec,
      maxSec,
      expectedMin: Math.max(1, Math.round(expectedSec / 60)),
      minMin: Math.max(1, Math.round(minSec / 60)),
      maxMin: Math.max(1, Math.round(maxSec / 60)),
      etaTs,
      minTs: nowMs + minSec * 1000,
      maxTs: nowMs + maxSec * 1000,
      etaTimeStr: formatTimeHM(etaTs),
      commuteMin,
      leaveTs,
      leaveInMin,
      leaveTimeStr: leaveTs !== null ? formatTimeHM(leaveTs) : null,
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

  // ---------- Speech Synthesis (with Chrome Stuck-TTS Guard) ----------
  function refreshVoices() {
    if (!('speechSynthesis' in window)) return;
    const list = window.speechSynthesis.getVoices();
    if (list && list.length > 0) {
      cachedVoices = list;
    }
  }

  function getChineseVoices() {
    refreshVoices();
    const zh = cachedVoices.filter((v) => /^zh/i.test(v.lang));
    const score = (v) => {
      let s = 0;
      if (/^zh[-_]tw/i.test(v.lang)) s += 100;
      else if (/^zh[-_]hk/i.test(v.lang)) s += 50;
      if (/natural|online|google|hsiaochen|yunjhe|meijia/i.test(v.name)) s += 30;
      return s;
    };
    return [...zh].sort((a, b) => score(b) - score(a));
  }

  function pickChineseVoice() {
    refreshVoices();
    if (!cachedVoices.length) return null;

    if (config.voiceName) {
      const exact = cachedVoices.find((v) => v.name === config.voiceName);
      if (exact) return exact;
    }

    const sorted = getChineseVoices();
    return sorted[0] || null;
  }

  function populateVoiceSelector() {
    const sel = document.getElementById('mpvr-voice-select');
    if (!sel) return;
    const voices = getChineseVoices();
    const current = config.voiceName || '';
    sel.innerHTML = `<option value="">自動最佳中文語音</option>`;
    for (const v of voices) {
      const opt = document.createElement('option');
      opt.value = v.name;
      opt.textContent = `${v.name} (${v.lang})`;
      if (v.name === current) opt.selected = true;
      sel.appendChild(opt);
    }
  }

  // ---------- Gentle Pre-Speech Chime & Desktop Notifications ----------
  function playWakeupChime() {
    if (!config.chimeBeforeSpeech) return false;
    try {
      const AudioCtx = window.AudioContext || window.webkitAudioContext;
      if (!AudioCtx) return false;
      if (!chimeAudioCtx) chimeAudioCtx = new AudioCtx();
      if (chimeAudioCtx.state === 'suspended') {
        chimeAudioCtx.resume().catch(() => {});
      }
      const now = chimeAudioCtx.currentTime;
      const vol = clamp(Number(config.volume) || 1.0, 0.1, 1.0) * 0.14;
      const playTone = (freq, startOffset, dur) => {
        const osc = chimeAudioCtx.createOscillator();
        const gain = chimeAudioCtx.createGain();
        osc.type = 'sine';
        osc.frequency.setValueAtTime(freq, now + startOffset);
        gain.gain.setValueAtTime(0.0001, now + startOffset);
        gain.gain.exponentialRampToValueAtTime(vol, now + startOffset + 0.02);
        gain.gain.exponentialRampToValueAtTime(0.0001, now + startOffset + dur);
        osc.connect(gain);
        gain.connect(chimeAudioCtx.destination);
        osc.start(now + startOffset);
        osc.stop(now + startOffset + dur + 0.02);
      };
      playTone(587.33, 0, 0.11); // D5
      playTone(880.0, 0.09, 0.14); // A5
      if (chimeSuspendTimer) clearTimeout(chimeSuspendTimer);
      chimeSuspendTimer = setTimeout(() => {
        chimeSuspendTimer = null;
        if (chimeAudioCtx && chimeAudioCtx.state === 'running') {
          chimeAudioCtx.suspend().catch(() => {});
        }
      }, 450);
      return true;
    } catch (_) {
      return false;
    }
  }

  function sendDesktopNotification(title, text) {
    if (!config.desktopNotify) return;
    try {
      if (typeof GM_notification === 'function') {
        GM_notification({
          title,
          text,
          timeout: 8000,
          highlight: true
        });
        return;
      }
    } catch (_) {}
    try {
      if ('Notification' in window) {
        if (Notification.permission === 'granted') {
          new Notification(title, { body: text });
        } else if (Notification.permission === 'default') {
          Notification.requestPermission().then((perm) => {
            if (perm === 'granted') new Notification(title, { body: text });
          });
        }
      }
    } catch (_) {}
  }

  function speakText(text, options = {}) {
    if (!('speechSynthesis' in window)) {
      addLog('瀏覽器不支援語音播報（Web Speech API）', 'warn');
      return;
    }

    const synth = window.speechSynthesis;
    const now = Date.now();

    // 邊界防護 #8：解除 Chrome 長時間掛機後 TTS 進入 paused / stuck 狀態
    if (synth.paused) {
      try { synth.resume(); } catch (_) {}
    }
    if (synth.speaking && lastSpeakStartTs > 0 && now - lastSpeakStartTs > 15000) {
      try { synth.cancel(); } catch (_) {}
    }

    const repeatCount = Math.max(1, Math.min(3, Number(options.repeat ?? config.repeat) || 1));
    const voice = pickChineseVoice();

    if (options.interrupt) {
      synth.cancel();
    }

    const doSpeak = () => {
      for (let i = 0; i < repeatCount; i++) {
        const utter = new SpeechSynthesisUtterance(text);
        utter.lang = voice ? voice.lang : 'zh-TW';
        if (voice) utter.voice = voice;
        utter.rate = clamp(Number(config.rate) || 1.0, 0.6, 1.6);
        utter.volume = clamp(Number(config.volume) || 1.0, 0.1, 1.0);
        utter.pitch = 1.0;

        utter.onstart = () => {
          lastSpeakStartTs = Date.now();
        };
        utter.onend = () => {
          lastSpeakStartTs = 0;
        };
        utter.onerror = (e) => {
          lastSpeakStartTs = 0;
          if (e.error !== 'interrupted' && e.error !== 'canceled') {
            addLog(`語音播報錯誤：${e.error}`, 'warn');
          }
        };

        synth.speak(utter);
      }
    };

    const chimed = !options.noChime && playWakeupChime();
    if (chimed) {
      setTimeout(doSpeak, 180);
    } else {
      doSpeak();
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

  function isPreOpenRaw(rawText) {
    const trimmed = (rawText || '').trim();
    if (!trimmed || trimmed === '--' || trimmed === '-') return false;
    const match = trimmed.match(/\d+/);
    if (!match) return false;
    return parseInt(match[0], 10) === 0;
  }

  function parseCallNumber(rawText) {
    const trimmed = (rawText || '').trim();
    if (!trimmed || trimmed === '--' || trimmed === '-') return null;
    const match = trimmed.match(/\d+/);
    if (!match) return null;
    const num = parseInt(match[0], 10);
    // 0 號視為開診預備，不計入看診號碼、時間軸與均速統計
    return Number.isFinite(num) && num > 0 ? num : null;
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
          myNumber: '',
          patientName: ''
        };
      } else if (config.rooms[id].patientName === undefined) {
        config.rooms[id].patientName = '';
      }

      // 先確保時間軸已載入，再讓 sessionStats 繼承時間軸裡的絕對叫號時間戳
      ensureRoomTimeline(id, num, nowMs);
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

  function getRoomPatientLabel(roomId) {
    const raw = (config.rooms[roomId] && config.rooms[roomId].patientName) || '';
    return raw.trim();
  }

  function evaluateRoomChange(room, newNum) {
    const roomCfg = config.rooms[room.id];
    if (!roomCfg || !roomCfg.selected) return;
    if (!monitoringActive) return;

    const myNum = parseCallNumber(roomCfg.myNumber);
    const patient = getRoomPatientLabel(room.id);
    const patientPrefix = patient ? `${patient}，` : '';
    const leadCount = getLeadCount();
    const spokenNum = numberToChinese(newNum);

    let speechMsg = '';
    let logMsg = '';
    let notifyTitle = '';
    let level = 'info';

    if (myNum !== null) {
      const diff = myNum - newNum;
      const pred = diff > 0 ? predictWaitTime(room.id, diff) : null;
      const etaSpeech =
        pred && pred.ready ? `，預估約${numberToChinese(pred.expectedMin)}分鐘` : '';
      const etaLog = pred && pred.ready ? `（約 ${pred.expectedMin} 分）` : '';

      if (diff === 0) {
        speechMsg = `${room.speechName}，${spokenNum}號，${patientPrefix}已到號，請立即報到`;
        logMsg = `${room.speechName} ${newNum}號，${patient ? `${patient} ` : ''}已到號，請立即報到！`;
        notifyTitle = `🔔 已到號！${room.speechName} #${newNum}${patient ? `（${patient}）` : ''}`;
        level = 'urgent';
      } else if (diff > 0 && diff <= leadCount) {
        speechMsg = `${room.speechName}，${spokenNum}號，${patientPrefix}還有${numberToChinese(diff)}號${etaSpeech}，請到診所報到`;
        logMsg = `${room.speechName} ${newNum}號，${patient ? `${patient} ` : ''}剩 ${diff} 號${etaLog}，請到診所報到`;
        notifyTitle = `🔔 即將到號（剩 ${diff} 號${patient ? ` · ${patient}` : ''}）`;
        level = 'alert';
      } else if (diff < 0 && diff >= -2) {
        if (config.mode === 'all' || diff === -1) {
          speechMsg = `${room.speechName}，${spokenNum}號，${patientPrefix}已過號`;
          logMsg = `${room.speechName} ${newNum}號，${patient ? `${patient} ` : ''}已過號`;
          notifyTitle = `⚠️ 已過號！${room.speechName} #${newNum}${patient ? `（${patient}）` : ''}`;
          level = 'warn';
        }
      } else if (config.mode === 'milestone') {
        let hitMilestone = false;
        let milestoneLabel = '';
        if (pred && pred.ready) {
          for (const mMin of [30, 15, 10]) {
            const mKey = `${room.id}_${myNum}_m${mMin}`;
            if (pred.expectedMin <= mMin && !milestoneAlertedKeys.has(mKey)) {
              milestoneAlertedKeys.add(mKey);
              hitMilestone = true;
              milestoneLabel = `預估剩約${numberToChinese(pred.expectedMin)}分鐘`;
              break;
            }
          }
        }
        if (!hitMilestone && newNum % 5 === 0) {
          hitMilestone = true;
          milestoneLabel = `還有${numberToChinese(diff)}號${etaSpeech}`;
        }
        if (hitMilestone) {
          speechMsg = `${room.speechName}，${spokenNum}號，${patientPrefix}${milestoneLabel}`;
          logMsg = `📍 里程碑：${room.speechName} #${newNum}（${patient ? `${patient} ` : ''}剩 ${diff} 號${etaLog}）`;
          level = 'info';
        }
      } else if (config.mode === 'all') {
        speechMsg = `${room.speechName}，${spokenNum}號`;
        logMsg = `${room.speechName} ${newNum}號`;
      }
    } else if (config.mode === 'all' || (config.mode === 'milestone' && newNum % 5 === 0)) {
      speechMsg = `${room.speechName}，${spokenNum}號`;
      logMsg = `${room.speechName} ${newNum}號`;
    }

    if (speechMsg) {
      speakText(speechMsg);
      addLog(logMsg, level);
    }
    if (notifyTitle) {
      sendDesktopNotification(notifyTitle, logMsg);
    }
  }

  function checkDepartureAlerts() {
    const commuteMin = getCommuteMin();
    if (commuteMin <= 0) return;

    for (const room of discoveredRooms) {
      const roomCfg = config.rooms[room.id];
      if (!roomCfg || !roomCfg.selected || room.lastNum === null) continue;
      const myNum = parseCallNumber(roomCfg.myNumber);
      if (myNum === null) continue;
      const tl = timelineStore[room.id];
      if (tl && tl.isClosed) continue;

      const baseNum = tl && tl.highWaterMark !== null ? tl.highWaterMark : room.lastNum;
      const rem = myNum - baseNum;
      if (rem <= 0) continue;

      const pred = predictWaitTime(room.id, rem);
      if (!pred || !pred.ready || pred.leaveInMin === null) continue;

      const alertKey = `${room.id}_${myNum}_${commuteMin}`;
      if (pred.leaveInMin <= 0 && !leaveAlertedKeys.has(alertKey)) {
        leaveAlertedKeys.add(alertKey);
        const patient = getRoomPatientLabel(room.id);
        const patientPrefix = patient ? `${patient}，` : '';
        const msg = `${room.speechName}，${patientPrefix}距離${numberToChinese(myNum)}號預估約${numberToChinese(pred.expectedMin)}分鐘，現在該出門了`;
        const logText = `🚶 建議現在出門！${room.speechName}${patient ? `（${patient}）` : ''} 目前 #${room.lastNum}，預估 ${pred.etaTimeStr} 到 #${myNum}`;
        addLog(logText, 'urgent');
        sendDesktopNotification(`🚶 現在該出門了！（${room.speechName}${patient ? ` · ${patient}` : ''}）`, logText);
        if (monitoringActive) {
          speakText(msg, { repeat: 1 });
        }
      }
    }
  }

  // ---------- v3.0 Experience Helpers: Confidence, Heartbeat, Action State, ETA Reason & Freeze Guard ----------
  function getPaceConfidence(pace) {
    if (!pace || !pace.ready) {
      return { level: 'low', label: '⚪ 初估累積中', detail: '等待更多有效跳號樣本' };
    }
    if (
      (pace.maeMin !== null && pace.maeMin <= 2.5 && pace.sessCount >= 3) ||
      (pace.slotHistCount >= 10 && pace.sessCount >= 3)
    ) {
      const errTxt = pace.maeMin !== null ? ` ±${pace.maeMin.toFixed(1)}分` : '';
      return { level: 'high', label: `🟢 高信心${errTxt}`, detail: '本診次與歷史樣本充足' };
    }
    if (pace.sessCount >= 2 || pace.histCount >= 5) {
      return { level: 'mid', label: '🟡 中信心', detail: '已結合近期與歷史均速' };
    }
    return { level: 'low', label: '⚪ 初估中', detail: '樣本仍少，建議多留緩衝' };
  }

  function formatMMSS(sec) {
    const s = Math.max(0, Math.floor(sec));
    const m = Math.floor(s / 60);
    const r = s % 60;
    return `${String(m).padStart(2, '0')}:${String(r).padStart(2, '0')}`;
  }

  function getCurrentPatientHeartbeat(room) {
    const tl = timelineStore[room.id];
    const isClosed = Boolean((tl && tl.isClosed) || room.lastNum === null);
    if (isClosed) return { active: false, isClosed: true };
    const lastEvt = tl && Array.isArray(tl.events) && tl.events.length ? tl.events[tl.events.length - 1] : null;
    if (!lastEvt) return { active: false, isClosed: false };

    const pace = getRoomPaceSummary(room.id);
    const nowMs = Date.now();
    const elapsedSec = Math.max(0, (nowMs - lastEvt.ts) / 1000);
    const startKnown = lastEvt.startKnown !== false && !lastEvt.isInitialSeed;
    const refSec = pace.ready ? pace.normalSec : 180;
    const ratio = refSec > 0 ? elapsedSec / refSec : 0;

    let status = 'normal';
    let statusText = startKnown ? '正常看診中' : '開頁前已開始';
    if (startKnown && pace.ready) {
      if (ratio >= LATE_INSERT_RATIO_MIN) {
        status = 'late-suspect';
        statusText = '⚡ 疑似口頭插過號中';
      } else if (ratio >= 1.05) {
        status = 'slow';
        statusText = '本號看診較久';
      }
    }

    return {
      active: true,
      isClosed: false,
      startKnown,
      elapsedSec,
      elapsedStr: formatMMSS(elapsedSec),
      refSec,
      refStr: formatMMSS(refSec),
      pct: Math.min(100, Math.round(ratio * 100)),
      status,
      statusText
    };
  }

  function computeActionState(room) {
    const tl = timelineStore[room.id];
    const isClosed = Boolean((tl && tl.isClosed) || room.lastNum === null);
    const roomCfg = config.rooms[room.id] || {};
    const myNum = parseCallNumber(roomCfg.myNumber);
    const patient = getRoomPatientLabel(room.id);
    const leadCount = getLeadCount();
    const baseNum = tl && tl.highWaterMark !== null ? tl.highWaterMark : room.lastNum;
    const pace = getRoomPaceSummary(room.id);

    if (isClosed) {
      const preOpen = isPreOpenRaw(room.lastRaw);
      return {
        tone: preOpen ? 'prep' : 'closed',
        badge: preOpen ? '⏳ 開診預備中' : '🌙 休診中',
        headline: preOpen
          ? '目前顯示 0 號（開診預備中）'
          : tl && tl.autoClosed
            ? '本診段已推定結束'
            : '目前尚未開診／已休診',
        subline: preOpen ? '0 號不計入統計，待正式叫號後自動開始追蹤' : '待開診跳號後自動恢復追蹤'
      };
    }

    if (myNum === null || baseNum === null) {
      return {
        tone: 'idle',
        badge: '🧠 靜音學習中',
        headline: `目前看到 #${room.lastNum}`,
        subline: pace.ready
          ? `均速 ${pace.avgMinPerNum.toFixed(1)} 分/號（填入「我的號碼」即啟動出發倒數）`
          : '等待有效跳號累積均速模型，填入「我的號碼」即可預測到號'
      };
    }

    const rem = myNum - baseNum;
    const who = patient ? `${patient} ` : '';
    if (rem === 0) {
      return {
        tone: 'urgent',
        badge: '🔴 已到號！',
        headline: `${who}#${myNum} 請立即進診間報到`,
        subline: `${room.speechName} 目前正叫 #${room.lastNum}`
      };
    }
    if (rem < 0) {
      return {
        tone: 'urgent',
        badge: '⚠️ 已過號',
        headline: `${who}#${myNum} 已過 ${Math.abs(rem)} 號`,
        subline: '請盡快向護理師／櫃檯報到安排過號穿插'
      };
    }

    const pred = predictWaitTime(room.id, rem);
    const etaPart = pred && pred.ready ? `預計 ${pred.etaTimeStr} 到號（約 ${pred.expectedMin} 分）` : '均速學習中';

    if (rem <= 2) {
      return {
        tone: 'urgent',
        badge: '🔴 即將叫號',
        headline: `${who}只剩 ${rem} 號，請在診間門口等候！`,
        subline: etaPart
      };
    }

    if (pred && pred.ready && pred.leaveInMin !== null) {
      if (pred.leaveInMin <= 0) {
        return {
          tone: 'leave',
          badge: '🟠 現在出發！',
          headline: `${who}現在出門剛剛好（${etaPart}）`,
          subline: `已含通勤＋緩衝 ${pred.commuteMin} 分｜剩 ${rem} 號`
        };
      }
      if (pred.leaveInMin <= 10) {
        return {
          tone: 'prep',
          badge: '🟡 準備出門',
          headline: `${who}${pred.leaveInMin} 分鐘後出發（建議 ${pred.leaveTimeStr} 出門）`,
          subline: `先準備健保卡與鑰匙！${etaPart}`
        };
      }
      return {
        tone: 'calm',
        badge: '🟢 安心等待',
        headline: `${who}距離出發還有 ${pred.leaveInMin} 分鐘（${pred.leaveTimeStr} 出門）`,
        subline: `${etaPart}｜剩 ${rem} 號`
      };
    }

    if (rem <= leadCount) {
      return {
        tone: 'leave',
        badge: '🟠 請去報到',
        headline: `${who}剩 ${rem} 號（已進入提前 ${leadCount} 號範圍）`,
        subline: etaPart
      };
    }

    return {
      tone: 'calm',
      badge: '🟢 安心等待',
      headline: `${who}還差 ${rem} 號 · ${etaPart}`,
      subline: pred && pred.ready ? `樂觀～保守區間 ${pred.minMin}~${pred.maxMin} 分` : '持續背景學習中'
    };
  }

  function updateEtaShiftReason(room, tlInfo) {
    const roomCfg = config.rooms[room.id] || {};
    const myNum = parseCallNumber(roomCfg.myNumber);
    const tl = timelineStore[room.id];
    const baseNum = tl && tl.highWaterMark !== null ? tl.highWaterMark : room.lastNum;
    if (myNum === null || baseNum === null || myNum <= baseNum) return;

    const rem = myNum - baseNum;
    const pred = predictWaitTime(room.id, rem);
    if (!pred || !pred.ready) return;

    const prev = lastEtaSnapshot[room.id];
    const nowMs = Date.now();
    if (prev && prev.myNum === myNum && prev.etaTs) {
      const deltaMin = Math.round((pred.etaTs - prev.etaTs) / 60000);
      if (Math.abs(deltaMin) >= 2) {
        let reason = '';
        if (tlInfo && (tlInfo.prevWasQuickSkip || tlInfo.advancedNormalBy > 1)) {
          reason = '剛剛跳過無人號碼';
        } else if (tlInfo && tlInfo.isLateReturn) {
          reason = '過號回診插隊';
        } else if (
          tlInfo &&
          typeof tlInfo.actualDurationSec === 'number' &&
          pred.normalSec &&
          tlInfo.actualDurationSec > pred.normalSec * 1.35
        ) {
          reason = `前號看診 ${formatDurationShort(tlInfo.actualDurationSec)} 較久`;
        } else if (
          tlInfo &&
          typeof tlInfo.actualDurationSec === 'number' &&
          pred.normalSec &&
          tlInfo.actualDurationSec < pred.normalSec * 0.72
        ) {
          reason = `前號僅 ${formatDurationShort(tlInfo.actualDurationSec)} 較快`;
        } else {
          reason = deltaMin > 0 ? '近期節奏略放慢' : '近期節奏加快';
        }
        const dir = deltaMin > 0 ? `⏪ 延後 ${deltaMin} 分` : `⏩ 提前 ${Math.abs(deltaMin)} 分`;
        lastEtaReason[room.id] = { text: `${dir}（${reason}）`, ts: nowMs };
      }
    }
    lastEtaSnapshot[room.id] = { myNum, etaTs: pred.etaTs, ts: nowMs };
  }

  function trackTargetCompletion(room) {
    const roomCfg = config.rooms[room.id] || {};
    const myNum = parseCallNumber(roomCfg.myNumber);
    const tl = timelineStore[room.id];
    if (myNum === null || !tl || tl.isClosed || room.lastNum === null) return;

    const baseNum = tl.highWaterMark !== null ? tl.highWaterMark : room.lastNum;
    const key = `${room.id}_${myNum}`;

    if (baseNum < myNum) {
      if (!targetWatchStart[key]) {
        const pred = predictWaitTime(room.id, myNum - baseNum);
        targetWatchStart[key] = {
          roomId: room.id,
          myNum,
          startNum: baseNum,
          startTs: Date.now(),
          initialEtaTs: pred && pred.ready ? pred.etaTs : null
        };
      }
      return;
    }

    // 當進度超過我的號碼（代表已經看完下一號開始）且本次有全程追蹤過，彈出看診完成總結卡
    if (baseNum > myNum && targetWatchStart[key] && !completedSummaryShown.has(key)) {
      completedSummaryShown.add(key);
      const watch = targetWatchStart[key];
      const waitedMin = Math.max(1, Math.round((Date.now() - watch.startTs) / 60000));
      const errMin =
        watch.initialEtaTs !== null
          ? Math.round(Math.abs(Date.now() - watch.initialEtaTs) / 60000)
          : null;
      const pace = getRoomPaceSummary(room.id);
      showCompletionCard(room, {
        myNum,
        startNum: watch.startNum,
        waitedMin,
        errMin,
        avgMinPerNum: pace.ready ? pace.avgMinPerNum : null
      });
    }
  }

  async function probeServerForFreeze(nowMs) {
    if (freezeProbeInFlight) return;
    const anyRoomActive = discoveredRooms.some((r) => {
      const tl = timelineStore[r.id];
      return r.lastNum !== null && !(tl && tl.isClosed);
    });
    if (!anyRoomActive) {
      freezeProbeStatus = '';
      return;
    }
    const idleMs = nowMs - lastAnyRoomChangeTs;
    if (idleMs < 8 * 60 * 1000) {
      freezeProbeStatus = '';
      return;
    }
    if (nowMs - lastFreezeProbeTs < 3 * 60 * 1000) return;

    freezeProbeInFlight = true;
    lastFreezeProbeTs = nowMs;
    try {
      const res = await fetch(location.href, { cache: 'no-store', credentials: 'same-origin' });
      if (!res.ok) throw new Error(`HTTP ${res.status}`);
      const html = await res.text();
      const doc = new DOMParser().parseFromString(html, 'text/html');
      let mismatch = null;
      for (const room of discoveredRooms) {
        const remoteEl = doc.getElementById(room.id);
        if (!remoteEl) continue;
        const remoteNum = parseCallNumber(remoteEl.textContent || '');
        if (remoteNum !== null && room.lastNum !== null && remoteNum !== room.lastNum) {
          mismatch = { room, remoteNum };
          break;
        }
      }
      if (mismatch) {
        freezeProbeStatus = '⚠️ 網頁進度卡住';
        addLog(
          `⚠️ 偵測到原網頁靜默卡住（${mismatch.room.speechName} 伺服器已到 #${mismatch.remoteNum}），${config.autoReloadOnFreeze ? '即將自動重整恢復' : '建議手動按 F5'}`,
          'urgent'
        );
        sendDesktopNotification(
          '⚠️ 看診網頁進度卡住',
          `${mismatch.room.speechName} 伺服器最新進度已到 #${mismatch.remoteNum}，正在恢復同步`
        );
        if (config.autoReloadOnFreeze) {
          flushDirtyStorage(true);
          setTimeout(() => location.reload(), 1200);
        }
      } else {
        freezeProbeStatus = '🟢 連線正常';
      }
    } catch (_) {
      freezeProbeStatus = '⚠️ 連線探測失敗';
    } finally {
      freezeProbeInFlight = false;
    }
  }

  function stopHeartbeatTicker() {
    if (heartbeatTimer) {
      clearInterval(heartbeatTimer);
      heartbeatTimer = null;
    }
  }

  function startHeartbeatTicker() {
    if (document.hidden) return;
    if (heartbeatTimer) return;
    heartbeatTimer = setInterval(() => {
      tickHeartbeatUI();
    }, 1000);
  }

  function bindVisibilityLifecycle() {
    document.addEventListener('visibilitychange', () => {
      if (document.hidden) {
        stopHeartbeatTicker();
        // Level 2：切去背景分頁時立即將 RAM 緩衝檢查點落盤，防意外當機
        flushDirtyStorage(true);
      } else {
        startHeartbeatTicker();
        updateZenHero();
        renderTimelineChart(true);
        updateLastCheckTime();
        tickHeartbeatUI();
      }
    });
  }

  function tickHeartbeatUI() {
    if (document.hidden) return;
    const room = getPrimaryTrackedRoom();
    if (!room) return;
    const tl = timelineStore[room.id];
    const isClosed = Boolean((tl && tl.isClosed) || room.lastNum === null);
    if (isClosed && !config.zenMode && config.chartCollapsed) return;

    const hb = getCurrentPatientHeartbeat(room);
    const fillEls = document.querySelectorAll('[data-mpvr-hb-fill]');
    const textEls = document.querySelectorAll('[data-mpvr-hb-text]');
    const statusEls = document.querySelectorAll('[data-mpvr-hb-status]');
    if (!fillEls.length && !textEls.length) return;

    if (!hb.active) {
      fillEls.forEach((el) => { el.style.width = '0%'; });
      textEls.forEach((el) => { el.textContent = hb.isClosed ? '休診中' : '--:--'; });
      statusEls.forEach((el) => { el.textContent = ''; });
      return;
    }

    const color =
      hb.status === 'late-suspect'
        ? '#8b5cf6'
        : hb.status === 'slow'
          ? '#f59e0b'
          : '#3b82f6';
    fillEls.forEach((el) => {
      el.style.width = `${hb.pct}%`;
      el.style.background = color;
    });
    textEls.forEach((el) => {
      el.textContent = `已看 ${hb.elapsedStr} / 均速 ${hb.refStr}`;
    });
    statusEls.forEach((el) => {
      el.textContent = hb.statusText;
      el.style.color = color;
    });
  }

  function checkAllRooms(source = 'poll') {
    if (discoveredRooms.some((r) => !document.body.contains(r.el))) {
      discoverRooms();
      attachObservers();
      renderRoomList();
      renderChartTabs();
    }

    const nowMs = Date.now();
    // 邊界防護 #5：偵測 Chrome 背景分頁節流或電腦曾休眠
    const fromThrottled = source === 'poll' && nowMs - lastPollTickTs > THROTTLE_GAP_MS;
    lastPollTickTs = nowMs;

    let anyChanged = false;
    for (const room of discoveredRooms) {
      const tl = timelineStore[room.id];
      if (tl) pruneExpiredLateList(tl, nowMs);

      const rawText = (room.el.textContent || '').trim();
      const newNum = parseCallNumber(rawText);

      if (rawText !== room.lastRaw) {
        const oldNum = room.lastNum;
        room.lastRaw = rawText;
        room.lastNum = newNum;
        anyChanged = true;
        lastAnyRoomChangeTs = nowMs;

        if (newNum === null && oldNum !== null) {
          markRoomSessionClosed(room.id, nowMs, { autoClosed: false });
          if (isPreOpenRaw(rawText)) {
            addLog(`${room.speechName}已顯示 0 號（開診預備中）`, 'info');
          } else {
            addLog(`${room.speechName}已顯示 --，本診段結束`, 'info');
          }
        } else if (newNum === null && oldNum === null && isPreOpenRaw(rawText)) {
          addLog(`${room.speechName}已顯示 0 號（開診預備中，待正式叫號）`, 'info');
        } else if (newNum !== null && newNum !== oldNum) {
          const tlInfo = recordTimelineEvent(room.id, newNum, nowMs, { fromThrottled });
          recordTimingObservation(room.id, oldNum, newNum, nowMs, tlInfo, { fromThrottled });
          if (!tlInfo.isMisclickUndo) {
            updateEtaShiftReason(room, tlInfo);
            evaluateRoomChange(room, newNum);
          }
        }
      } else if (checkAutoCloseStaleRoom(room, nowMs)) {
        anyChanged = true;
      }
      trackTargetCompletion(room);
    }

    if (anyChanged || source === 'init') {
      updateRoomBadges();
    }
    checkDepartureAlerts();
    probeServerForFreeze(nowMs);
    updateTabTitleAndFavicon();
    updatePipWindow();
    if (!document.hidden) {
      updateZenHero();
      renderTimelineChart(anyChanged || source === 'init');
      updateLastCheckTime();
    }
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
    if (!svg || svgTooltipsBound) return;
    svgTooltipsBound = true;
    const tip = ensureTooltipEl();
    let activeMarker = null;

    svg.addEventListener('mouseover', (e) => {
      const node = e.target && e.target.closest ? e.target.closest('[data-tip]') : null;
      if (!node || node === activeMarker) return;
      activeMarker = node;
      isChartHovering = true;
      tip.innerHTML = node.getAttribute('data-tip');
      tip.style.display = 'block';
      positionTooltip(tip, e);
    });

    svg.addEventListener('mousemove', (e) => {
      if (!activeMarker) return;
      positionTooltip(tip, e);
    });

    svg.addEventListener('mouseout', (e) => {
      if (!activeMarker) return;
      const related = e.relatedTarget;
      if (related && activeMarker.contains(related)) return;
      activeMarker = null;
      isChartHovering = false;
      tip.style.display = 'none';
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
  function setChartZoom(newZoom) {
    config.chartZoom = Math.round(clamp(newZoom, 0.4, 3.0) * 100) / 100;
    saveConfig();
    const zoomLabel = document.getElementById('mpvr-zoom-reset-btn');
    if (zoomLabel) zoomLabel.textContent = `${Math.round(config.chartZoom * 100)}%`;
    renderTimelineChart(true);
  }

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
            <div class="mpvr-zoom-group" title="縮放時間軸（也可按住 Ctrl + 滾輪）">
              <button type="button" class="mpvr-chart-btn" id="mpvr-zoom-out-btn">−</button>
              <button type="button" class="mpvr-chart-btn" id="mpvr-zoom-reset-btn">${Math.round(config.chartZoom * 100)}%</button>
              <button type="button" class="mpvr-chart-btn" id="mpvr-zoom-in-btn">+</button>
            </div>
            <button type="button" class="mpvr-chart-btn ${config.showFutureNumbers ? 'mpvr-toggle-on' : ''}" id="mpvr-future-toggle-btn" title="切換是否於時間軸顯示預估後續號碼位置">
              🔮 預測號:${config.showFutureNumbers ? '開' : '關'}
            </button>
            <button type="button" class="mpvr-chart-btn ${config.zenMode ? 'mpvr-toggle-on' : ''}" id="mpvr-zen-btn" title="切換全畫面專注候診模式（Alt+Z）">
              ✨ 專注
            </button>
            <button type="button" class="mpvr-chart-btn ${config.darkMode ? 'mpvr-toggle-on' : ''}" id="mpvr-dark-btn" title="切換深色主題（Alt+D）">
              ${config.darkMode ? '☀️ 淺色' : '🌙 深色'}
            </button>
            <button type="button" class="mpvr-chart-btn" id="mpvr-analytics-btn" title="檢視星期×診次歷史均速熱力圖與統計分析">
              📊 分析
            </button>
            <button type="button" class="mpvr-chart-btn" id="mpvr-pip-btn" title="開啟置頂迷你懸浮窗（Alt+P）">
              🪟 懸浮窗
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
          <div class="mpvr-chart-top-row">
            <div class="mpvr-chart-tabs" id="mpvr-chart-tabs"></div>
            <span id="mpvr-slot-badge" class="mpvr-slot-badge" title="依表定早(08:00)/午(15:00)/晚(18:30)診與號碼連續性自動判定排班時段"></span>
          </div>

          <div class="mpvr-late-bar" id="mpvr-late-bar">
            <span class="mpvr-late-title">過號列表：</span>
            <div class="mpvr-late-chips" id="mpvr-late-chips">
              <span class="mpvr-late-empty">目前無跳過號碼</span>
            </div>
            <button type="button" class="mpvr-btn-link" id="mpvr-clear-late-btn" style="display:none;margin-left:auto;" title="清空目前過號列表">
              清空
            </button>
          </div>

          <div class="mpvr-chart-summary" id="mpvr-chart-summary"></div>

          <div class="mpvr-chart-canvas-wrap ${config.chartOrientation === 'horizontal' ? 'mode-horizontal' : 'mode-vertical'}" id="mpvr-chart-canvas-wrap" title="滾輪捲動時間軸｜按住左鍵可拖曳｜Ctrl + 滾輪縮放">
            <svg id="mpvr-chart-svg" class="mpvr-chart-svg"></svg>
          </div>

          <div class="mpvr-chart-legend">
            <span><i class="mpvr-lg-dot normal"></i>一般看診</span>
            <span><i class="mpvr-lg-dot skip"></i>瞬間過號</span>
            <span><i class="mpvr-lg-dot late"></i>過號回診</span>
            <span><i class="mpvr-lg-dot active"></i>進行中</span>
            <span><i class="mpvr-lg-dot future"></i>預測後續</span>
            <span><i class="mpvr-lg-dot target"></i>預估到號</span>
            <span style="margin-left:auto;color:#94a3b8;">可拖曳 / Ctrl+滾輪縮放</span>
          </div>
        </div>
      </div>
    `;

    document.body.appendChild(root);

    const wrap = document.getElementById('mpvr-chart-canvas-wrap');
    const card = document.getElementById('mpvr-chart-card');
    const followBtn = document.getElementById('mpvr-follow-btn');
    const clearLateBtn = document.getElementById('mpvr-clear-late-btn');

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

    wrap.addEventListener(
      'wheel',
      (e) => {
        e.preventDefault();
        e.stopPropagation();
        if (e.ctrlKey) {
          const step = e.deltaY < 0 ? 0.2 : -0.2;
          setChartZoom(config.chartZoom + step);
          return;
        }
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

    let isDragging = false;
    let dragStartX = 0;
    let dragStartY = 0;
    let dragStartScrollLeft = 0;
    let dragStartScrollTop = 0;

    wrap.addEventListener('mousedown', (e) => {
      if (e.button !== 0) return;
      isDragging = true;
      isChartDragging = true;
      wrap.classList.add('dragging');
      dragStartX = e.clientX;
      dragStartY = e.clientY;
      dragStartScrollLeft = wrap.scrollLeft;
      dragStartScrollTop = wrap.scrollTop;
    });

    window.addEventListener('mousemove', (e) => {
      if (!isDragging) return;
      e.preventDefault();
      if (config.chartOrientation === 'horizontal') {
        wrap.scrollLeft = dragStartScrollLeft - (e.clientX - dragStartX);
      } else {
        wrap.scrollTop = dragStartScrollTop - (e.clientY - dragStartY);
      }
      syncAutoFollowFromScroll();
    });

    window.addEventListener('mouseup', () => {
      if (!isDragging) return;
      isDragging = false;
      isChartDragging = false;
      wrap.classList.remove('dragging');
    });

    wrap.addEventListener('scroll', () => {
      syncAutoFollowFromScroll();
    });

    followBtn.addEventListener('click', () => {
      chartAutoFollow = true;
      updateFollowBtnUI();
      scrollChartToLatest();
    });

    clearLateBtn.addEventListener('click', () => {
      const room =
        discoveredRooms.find((r) => r.id === config.chartRoomId) || discoveredRooms[0];
      if (!room || !timelineStore[room.id]) return;
      timelineStore[room.id].lateList = [];
      saveTimelineStore();
      updateRoomBadges();
      renderTimelineChart(true);
    });

    document.getElementById('mpvr-zoom-out-btn').addEventListener('click', () => {
      setChartZoom(config.chartZoom - 0.2);
    });
    document.getElementById('mpvr-zoom-reset-btn').addEventListener('click', () => {
      setChartZoom(1.0);
    });
    document.getElementById('mpvr-zoom-in-btn').addEventListener('click', () => {
      setChartZoom(config.chartZoom + 0.2);
    });

    const futureToggleBtn = document.getElementById('mpvr-future-toggle-btn');
    futureToggleBtn.addEventListener('click', () => {
      config.showFutureNumbers = !config.showFutureNumbers;
      futureToggleBtn.textContent = `🔮 預測號:${config.showFutureNumbers ? '開' : '關'}`;
      futureToggleBtn.classList.toggle('mpvr-toggle-on', config.showFutureNumbers);
      saveConfig();
      renderTimelineChart(true);
    });

    document.getElementById('mpvr-zen-btn').addEventListener('click', () => {
      toggleZenMode();
    });

    document.getElementById('mpvr-dark-btn').addEventListener('click', () => {
      toggleDarkMode();
    });

    document.getElementById('mpvr-analytics-btn').addEventListener('click', () => {
      openAnalyticsModal();
    });

    document.getElementById('mpvr-pip-btn').addEventListener('click', () => {
      togglePipWindow();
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
      renderTimelineChart(true);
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
        renderTimelineChart(true);
      }
    });

    const onWrapResize = debounce(() => {
      cachedChartWrapW = wrap.clientWidth;
      cachedChartWrapH = wrap.clientHeight;
      if (!config.chartCollapsed && !document.hidden) renderTimelineChart(true);
    }, 150);

    if (typeof ResizeObserver === 'function') {
      const ro = new ResizeObserver((entries) => {
        const cr = entries[0] && entries[0].contentRect;
        if (cr && cr.width > 0 && cr.height > 0) {
          cachedChartWrapW = Math.round(cr.width);
          cachedChartWrapH = Math.round(cr.height);
        }
        onWrapResize();
      });
      ro.observe(wrap);
    } else {
      window.addEventListener('resize', onWrapResize);
    }

    bindSvgTooltips(document.getElementById('mpvr-chart-svg'));
    renderChartTabs();
    renderTimelineChart(true);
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
        renderTimelineChart(true);
        updateTabTitleAndFavicon();
        updatePipWindow();
        updateZenHero();
      });
      tabsEl.appendChild(btn);
    }
  }

  function renderTimelineChart(force = false) {
    if (config.chartCollapsed || document.hidden) return;
    if (!force && (isChartHovering || isChartDragging)) return;
    const svg = document.getElementById('mpvr-chart-svg');
    const wrap = document.getElementById('mpvr-chart-canvas-wrap');
    const lateChips = document.getElementById('mpvr-late-chips');
    const clearLateBtn = document.getElementById('mpvr-clear-late-btn');
    const summaryEl = document.getElementById('mpvr-chart-summary');
    const slotBadgeEl = document.getElementById('mpvr-slot-badge');
    if (!svg || !wrap) return;

    const room =
      discoveredRooms.find((r) => r.id === config.chartRoomId) || discoveredRooms[0];
    if (!room) {
      svg.innerHTML = '';
      lastChartRenderKey = '';
      return;
    }

    const tabs = document.querySelectorAll('.mpvr-chart-tab');
    discoveredRooms.forEach((r, idx) => {
      if (tabs[idx]) {
        tabs[idx].textContent = `${r.speechName} (${r.lastRaw || '--'})`;
      }
    });

    const tl = timelineStore[room.id] || {
      dayKey: getDayKey(new Date()),
      sessionPeriod: inferPeriodFromHour(new Date(), room.lastNum),
      isClosed: room.lastNum === null,
      highWaterMark: room.lastNum,
      lateList: [],
      events: []
    };
    if (slotBadgeEl) {
      slotBadgeEl.textContent = `${DAY_LABELS[tl.dayKey] || ''}${PERIOD_LABELS[tl.sessionPeriod] || ''}`;
    }

    const roomCfg = config.rooms[room.id] || {};
    const myNum = parseCallNumber(roomCfg.myNumber);
    const leadCount = getLeadCount();
    const commuteMin = getCommuteMin();
    const nowMs = Date.now();
    const isClosed = Boolean(tl.isClosed || room.lastNum === null);
    const lastEvtForKey = tl.events && tl.events.length ? tl.events[tl.events.length - 1] : null;
    const wrapW = Math.max(220, cachedChartWrapW || (cachedChartWrapW = wrap.clientWidth));
    const wrapH = Math.max(180, cachedChartWrapH || (cachedChartWrapH = wrap.clientHeight));
    const timeBucket = Math.floor(nowMs / 15000);
    const renderKey = [
      room.id,
      room.lastRaw || '',
      config.chartOrientation,
      config.chartZoom,
      config.showFutureNumbers ? 1 : 0,
      myNum ?? '',
      leadCount,
      commuteMin,
      isClosed ? 1 : 0,
      tl.events ? tl.events.length : 0,
      lastEvtForKey ? `${lastEvtForKey.num}_${lastEvtForKey.ts}_${lastEvtForKey.durationSec ?? ''}` : '',
      (tl.lateList || []).map((x) => x.num).join(','),
      wrapW,
      wrapH,
      isClosed ? 'closed' : timeBucket
    ].join('|');

    if (!force && renderKey === lastChartRenderKey) {
      return;
    }
    lastChartRenderKey = renderKey;

    // 1. 渲染上方過號列表（點擊可手動移除已口頭叫號者，且 90 分鐘自動過期）
    if (lateChips) {
      if (tl.lateList && tl.lateList.length > 0) {
        lateChips.innerHTML = tl.lateList
          .map(
            (item) =>
              `<button type="button" class="mpvr-late-chip" data-late-num="${item.num}" title="加入時間 ${formatTimeHM(item.addedAt)}｜點擊移除">#${item.num} ×</button>`
          )
          .join('');
        lateChips.querySelectorAll('[data-late-num]').forEach((btn) => {
          btn.addEventListener('click', () => {
            const num = parseInt(btn.getAttribute('data-late-num'), 10);
            if (removeLateNumber(tl, num)) {
              saveTimelineStore();
              updateRoomBadges();
              renderTimelineChart(true);
            }
          });
        });
        if (clearLateBtn) clearLateBtn.style.display = 'inline-block';
      } else {
        lateChips.innerHTML = `<span class="mpvr-late-empty">目前無跳過號碼</span>`;
        if (clearLateBtn) clearLateBtn.style.display = 'none';
      }
    }

    const pace = getRoomPaceSummary(room.id);
    const baseNum = tl.highWaterMark !== null ? tl.highWaterMark : room.lastNum;
    const rem = !isClosed && myNum !== null && baseNum !== null && myNum > baseNum ? myNum - baseNum : 0;
    const pred = rem > 0 ? predictWaitTime(room.id, rem) : null;

    if (summaryEl) {
      const deltaBadge = !isClosed && pace.ready ? formatPaceDeltaBadge(pace.paceDeltaPct) : '';
      const e2ePart =
        pace.ready && pace.macroSecPerNum
          ? `｜E2E ${(pace.macroSecPerNum / 60).toFixed(1)}分`
          : '';
      const skipPart = pace.ready ? `｜跳號 ${pace.skipRatePct}%` : '';
      const errPart =
        pace.ready && pace.maeMin !== null
          ? `｜回測誤差 ±${pace.maeMin.toFixed(1)}分`
          : '';
      const avgText = pace.ready
        ? `平均 <strong>${pace.avgMinPerNum.toFixed(1)} 分/號</strong>（${pace.slotLabel} ${pace.slotHistCount} 筆${e2ePart}${skipPart}${errPart}） ${deltaBadge}`
        : `平均看診時間：<strong>累計跳號中</strong>（${pace.slotLabel}）`;

      let targetText = '';
      if (isClosed) {
        const preOpen = isPreOpenRaw(room.lastRaw);
        const closedMsg = preOpen
          ? '⏳ 目前顯示 0 號，開診預備中（不計入統計，待正式叫號開始）'
          : tl.autoClosed
            ? '🌙 久無跳號，自動推定本診段已結束（可能下班未歸零 --）'
            : '🌙 目前顯示 --，本診段已結束／尚未開診';
        targetText = `<div style="color:#64748b;font-weight:600;">${closedMsg}</div>`;
      } else if (myNum !== null && baseNum !== null) {
        if (rem > 0 && pred && pred.ready) {
          const leaveBadge =
            pred.leaveTimeStr !== null
              ? pred.leaveInMin <= 0
                ? `｜<span style="color:#dc2626;font-weight:700;">🚶 現在該出門！</span>`
                : `｜<span style="color:#0369a1;font-weight:700;">🚶 建議 ${pred.leaveTimeStr} 出門（約 ${pred.leaveInMin} 分後）</span>`
              : '';
          targetText = `<div>目標 <strong>#${myNum}</strong>（差 ${rem} 號，待補過號 ${pred.activeLateCount} 人／最多插 ${pred.maxLateSlots} 位）｜預估 <strong>${pred.etaTimeStr}</strong>（約 ${pred.expectedMin} 分，區間 ${pred.minMin}~${pred.maxMin} 分）${leaveBadge}</div>`;
        } else if (rem > 0) {
          targetText = `<div>目標 <strong>#${myNum}</strong>（差 ${rem} 號）｜等待下一次有效跳號即可推估時間</div>`;
        } else if (myNum === baseNum) {
          targetText = `<div>目標 <strong>#${myNum}</strong>｜<span style="color:#dc2626;font-weight:700;">已到號，請到診所報到！</span></div>`;
        } else {
          targetText = `<div>目標 <strong>#${myNum}</strong>｜目前進度 #${baseNum}（已過號）</div>`;
        }
      }

      const conf = getPaceConfidence(pace);
      const confBadge = `<span class="mpvr-conf-badge ${conf.level}" title="${escapeHtmlAttr(conf.detail)}">${conf.label}</span>`;
      const reasonObj = lastEtaReason[room.id];
      const reasonHtml =
        !isClosed && reasonObj && nowMs - reasonObj.ts < 20 * 60 * 1000
          ? `<span class="mpvr-reason-pill">${escapeHtml(reasonObj.text)}</span>`
          : '';
      const hbHtml = !isClosed
        ? `<div class="mpvr-hb-row"><span class="mpvr-hb-label">💓 目前 #${room.lastNum}</span><div class="mpvr-hb-track"><div class="mpvr-hb-fill" data-mpvr-hb-fill style="width:0%;"></div></div><span class="mpvr-hb-text" data-mpvr-hb-text>--:--</span><span class="mpvr-hb-status" data-mpvr-hb-status></span></div>`
        : '';

      summaryEl.innerHTML = `<div>⏱ ${avgText} ${confBadge}</div>${targetText}${reasonHtml ? `<div>${reasonHtml}</div>` : ''}${hbHtml}`;
      tickHeartbeatUI();
    }

    const events = tl.events || [];
    if (!events.length) {
      svg.setAttribute('viewBox', '0 0 300 120');
      svg.setAttribute('width', '100%');
      svg.setAttribute('height', '120');
      svg.innerHTML = `<text x="150" y="65" text-anchor="middle" fill="#6b7280" font-size="13">${isPreOpenRaw(room.lastRaw) ? '目前為開診預備中（0 號不計入統計）' : isClosed ? '目前為休診／待診狀態（--）' : '尚未偵測到有效看診號碼'}</text>`;
      return;
    }

    const prevScrollLeft = wrap.scrollLeft;
    const prevScrollTop = wrap.scrollTop;

    const hasActiveTarget = Boolean(!isClosed && myNum !== null && baseNum !== null && myNum > baseNum);
    // 若已休診，時間軸終點停在最後結算時刻，不再繼續往右拉長
    const effectiveNowMs = isClosed ? tl.updatedAt || events[events.length - 1].ts : nowMs;
    const lastEvtTs = events[events.length - 1].ts;
    const upcomingPreds =
      config.showFutureNumbers && !isClosed && pace.ready && baseNum !== null
        ? buildUpcomingPredictions(baseNum, lastEvtTs, effectiveNowMs, myNum, pace, pred)
        : [];

    if (config.chartOrientation === 'horizontal') {
      renderHorizontalSvg(svg, wrapW, wrapH, events, effectiveNowMs, myNum, leadCount, pred, hasActiveTarget, isClosed, upcomingPreds);
    } else {
      renderVerticalSvg(svg, wrapW, wrapH, events, effectiveNowMs, myNum, leadCount, pred, hasActiveTarget, isClosed, upcomingPreds);
    }

    bindSvgTooltips(svg);

    if (chartAutoFollow) {
      scrollChartToLatest();
    } else {
      wrap.scrollLeft = prevScrollLeft;
      wrap.scrollTop = prevScrollTop;
    }
  }

  function buildUpcomingPredictions(baseNum, lastEvtTs, nowMs, myNum, pace, pred) {
    if (!pace || !pace.ready || !pace.avgSecPerNum) return [];
    const avgMs = pace.avgSecPerNum * 1000;
    // 以目前這一號已開始的時間推算下一號（若已超過平均時間則至少在 15 秒後）
    const firstNextTs = Math.max(nowMs + 15000, lastEvtTs + avgMs);
    const items = [];

    if (myNum !== null && myNum > baseNum && pred && pred.ready) {
      const rem = myNum - baseNum;
      if (rem <= 1) return [];
      const maxCount = 6;
      const offsets = [];
      if (rem - 1 <= maxCount) {
        for (let k = 1; k < rem; k++) offsets.push(k);
      } else {
        // 永遠保留下一號 (+1)，其餘均勻抽樣到目標號前
        offsets.push(1);
        for (let i = 1; i < maxCount; i++) {
          const k = Math.round(1 + ((rem - 2) * i) / (maxCount - 1));
          if (k > 1 && k < rem && !offsets.includes(k)) offsets.push(k);
        }
      }
      const totalFutureMs = Math.max(30000, pred.etaTs - nowMs);
      for (const k of offsets) {
        const ts = k === 1
          ? Math.min(pred.etaTs - 10000, firstNextTs)
          : nowMs + (totalFutureMs * k) / rem;
        if (ts > nowMs && ts < pred.etaTs) {
          items.push({
            num: baseNum + k,
            ts,
            minFromNow: Math.max(1, Math.round((ts - nowMs) / 60000))
          });
        }
      }
      return items;
    }

    // 未填目標號碼（或目標已過）時，預設預估接下來 5 號，方便直接對照驗證均速是否準確
    const previewCount = 5;
    for (let k = 1; k <= previewCount; k++) {
      const ts = firstNextTs + (k - 1) * avgMs;
      items.push({
        num: baseNum + k,
        ts,
        minFromNow: Math.max(1, Math.round((ts - nowMs) / 60000))
      });
    }
    return items;
  }

  function buildTimelineScale({ visibleSpan, padStart, padEnd, firstTs, nowMs, eventCount, pred, hasActiveTarget, upcomingPreds, pxPerEvent }) {
    const zoom = clamp(Number(config.chartZoom) || 1.0, 0.4, 3.0);
    const usableVisible = Math.max(150, visibleSpan - padStart - padEnd);
    const hasTargetFuture = Boolean(hasActiveTarget && pred && pred.ready && pred.maxTs > nowMs);
    const lastUpcomingTs =
      upcomingPreds && upcomingPreds.length ? upcomingPreds[upcomingPreds.length - 1].ts : 0;
    const futureEndTs = Math.max(
      hasTargetFuture ? pred.maxTs : 0,
      lastUpcomingTs > nowMs ? lastUpcomingTs : 0
    );
    const hasFuture = futureEndTs > nowMs;

    const rawHistMs = Math.max(60 * 1000, nowMs - firstTs);
    const histPadStartMs = Math.max(15 * 1000, rawHistMs * 0.06);
    const domainStart = firstTs - histPadStartMs;
    const histSpanMs = Math.max(60 * 1000, nowMs - domainStart);

    const maxFutureBudget = hasFuture ? Math.min(Math.floor(usableVisible * 0.4), 240) : 0;
    const minFuturePx = hasFuture ? Math.min(125, maxFutureBudget) : 0;

    const minHistPx = Math.max(110, usableVisible - (hasFuture ? maxFutureBudget : 0));
    const desiredHistPx = Math.max(minHistPx * Math.min(zoom, 1.0), eventCount * pxPerEvent * zoom);
    const histPxPerMs = desiredHistPx / histSpanMs;

    let futurePx = 0;
    let futureCompressed = false;
    let futureSpanMs = 0;

    if (hasFuture) {
      futureSpanMs = Math.max(1000, futureEndTs - nowMs);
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
      hasTargetFuture,
      totalCanvasSpan,
      posOf
    };
  }

  function buildEventTooltip(ev, isLast, nextEv, nowMs, isClosed) {
    const typeLabel = ev.isLateReturn
      ? '過號回診'
      : ev.isQuickSkip
        ? '瞬間跳過（列為過號）'
        : isLast && !isClosed
          ? '目前看診中'
          : '一般看診';
    const durSec = nextEv
      ? ev.durationSec ?? (nextEv.ts - ev.ts) / 1000
      : ev.durationSec ?? (isClosed ? null : (nowMs - ev.ts) / 1000);
    let durLabel = '';
    if (durSec === null) {
      durLabel = '看診耗時：未知（重整或休診）';
    } else if (isLast && !isClosed) {
      durLabel = `已進行：${formatDurationShort(durSec)}`;
    } else {
      durLabel = `看診耗時：${formatDurationShort(durSec)}${ev.isOutlier ? '（異常較長，未計入均速）' : ''}`;
    }
    return escapeHtmlAttr(
      `<strong>#${ev.num}</strong>（${typeLabel}）<br/>叫號時間：${formatTimeHMS(ev.ts)}<br/>${durLabel}`
    );
  }

  function renderHorizontalSvg(svg, w, h, events, nowMs, myNum, leadCount, pred, hasActiveTarget, isClosed, upcomingPreds = []) {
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
      upcomingPreds,
      pxPerEvent: 54
    });

    const chartW = scale.totalCanvasSpan;
    const chartH = Math.max(180, h);
    const axisY = Math.round(padT + Math.max(24, (chartH - padT - padB) * 0.52));

    const xOf = scale.posOf;
    const nowX = scale.nowPos;
    const parts = [];

    const histTickCount = Math.max(3, Math.min(12, Math.floor(scale.desiredHistPx / 88)));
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

    parts.push(
      `<line x1="${padL}" y1="${axisY}" x2="${chartW - padR + 12}" y2="${axisY}" stroke="#cbd5e1" stroke-width="2" />`
    );

    if (scale.hasTargetFuture && myNum !== null) {
      const minX = xOf(pred.minTs);
      const maxX = xOf(pred.maxTs);
      const etaX = xOf(pred.etaTs);

      parts.push(
        `<rect x="${minX}" y="${axisY - 14}" width="${Math.max(8, maxX - minX)}" height="28" rx="6" fill="rgba(16, 185, 129, 0.16)" stroke="rgba(16, 185, 129, 0.45)" stroke-dasharray="3,2" />`
      );
      parts.push(
        `<line x1="${nowX}" y1="${axisY}" x2="${etaX}" y2="${axisY}" stroke="#10b981" stroke-width="2" stroke-dasharray="5,4" />`
      );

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
        `<strong>🎯 我的號碼 #${myNum}</strong><br/>預估到號：${pred.etaTimeStr}（約 ${pred.expectedMin} 分）<br/>綠色區間：${formatTimeHM(pred.minTs)} ~ ${formatTimeHM(pred.maxTs)}（${pred.minMin}~${pred.maxMin} 分，待補過號 ${pred.activeLateCount} 人／最多插 ${pred.maxLateSlots} 位）${pred.leaveTimeStr ? `<br/>建議出門：${pred.leaveTimeStr}（通勤+緩衝 ${pred.commuteMin} 分）` : ''}`
      );
      if (pred.leaveTs && pred.leaveTs > nowMs && pred.leaveTs < pred.etaTs) {
        const leaveX = xOf(pred.leaveTs);
        const leaveTip = escapeHtmlAttr(
          `<strong>🚶 建議出門時刻 ${pred.leaveTimeStr}</strong><br/>距離出發約 ${pred.leaveInMin} 分鐘（通勤+緩衝 ${pred.commuteMin} 分）`
        );
        parts.push(
          `<g class="mpvr-marker" data-tip="${leaveTip}"><circle cx="${leaveX}" cy="${axisY}" r="5.5" fill="#7c3aed" stroke="#ffffff" stroke-width="1.5" /><text x="${leaveX}" y="${axisY + 41}" text-anchor="middle" fill="#6d28d9" font-size="10" font-weight="700">🚶${pred.leaveTimeStr}</text></g>`
        );
      }
      parts.push(
        `<g class="mpvr-marker" data-tip="${etaTip}"><circle cx="${etaX}" cy="${axisY}" r="7" fill="#10b981" stroke="#ffffff" stroke-width="2" /><text x="${etaX}" y="${axisY - 22}" text-anchor="middle" fill="#047857" font-size="12" font-weight="700">🎯 #${myNum}</text><text x="${etaX}" y="${axisY - 9}" text-anchor="middle" fill="#059669" font-size="10.5">約 ${pred.etaTimeStr}</text></g>`
      );
      parts.push(
        `<text x="${etaX}" y="${chartH - padB + 20}" text-anchor="middle" fill="#059669" font-size="10.5" font-weight="600">${pred.etaTimeStr}</text>`
      );
    }

    // 預估後續號碼位置可視化（橫式）
    if (upcomingPreds.length > 0) {
      const lastUpX = xOf(upcomingPreds[upcomingPreds.length - 1].ts);
      if (!scale.hasTargetFuture) {
        parts.push(
          `<line x1="${nowX}" y1="${axisY}" x2="${lastUpX}" y2="${axisY}" stroke="#0284c7" stroke-width="2" stroke-dasharray="4,4" />`
        );
      }
      const upTiers = [15, 31, 47];
      const upTierRight = upTiers.map(() => -Infinity);
      upcomingPreds.forEach((up, idx) => {
        const ux = xOf(up.ts);
        const label = `#${up.num}`;
        const halfW = label.length * 4 + 4;
        let t = 0;
        for (let i = 0; i < upTiers.length; i++) {
          if (ux - halfW > upTierRight[i] + 5) {
            t = i;
            break;
          }
          t = (idx % upTiers.length);
        }
        upTierRight[t] = ux + halfW;
        const uy = axisY - upTiers[t];
        const upTip = escapeHtmlAttr(
          `<strong>🔮 預測 #${up.num}</strong><br/>預估叫號：${formatTimeHM(up.ts)}（約 ${up.minFromNow} 分後）`
        );
        parts.push(
          `<g class="mpvr-marker" data-tip="${upTip}"><circle cx="${ux}" cy="${axisY}" r="5" fill="#ffffff" stroke="#0284c7" stroke-width="1.8" stroke-dasharray="2.5,1.5" /><text x="${ux}" y="${uy}" text-anchor="middle" fill="#0369a1" font-size="10.5" font-weight="600">${label}</text></g>`
        );
        if (!scale.hasTargetFuture && (idx === 0 || idx === upcomingPreds.length - 1)) {
          parts.push(
            `<text x="${ux}" y="${chartH - padB + 20}" text-anchor="middle" fill="#0369a1" font-size="10">${formatTimeHM(up.ts)}</text>`
          );
        }
      });
    }

    for (let i = 0; i < events.length; i++) {
      const ev = events[i];
      const nextEv = events[i + 1];
      const x1 = xOf(ev.ts);
      const x2 = nextEv ? xOf(nextEv.ts) : nowX;
      const durSec = nextEv
        ? ev.durationSec ?? (nextEv.ts - ev.ts) / 1000
        : ev.durationSec ?? (isClosed ? null : (nowMs - ev.ts) / 1000);

      const lineColor = ev.isQuickSkip
        ? 'rgba(148, 163, 184, 0.4)'
        : ev.isLateReturn
          ? 'rgba(245, 158, 11, 0.42)'
          : 'rgba(37, 99, 235, 0.32)';
      parts.push(
        `<line x1="${x1}" y1="${axisY}" x2="${x2}" y2="${axisY}" stroke="${lineColor}" stroke-width="5" stroke-linecap="round" />`
      );

      if (x2 - x1 >= 36 && durSec !== null && durSec >= 1) {
        const midX = (x1 + x2) / 2;
        parts.push(
          `<text x="${midX}" y="${axisY + 18}" text-anchor="middle" fill="#64748b" font-size="10">${formatDurationShort(durSec)}</text>`
        );
      }
    }

    const tierOffsets = [15, 31, 47, 63];
    const tierLastRightX = tierOffsets.map(() => -Infinity);

    events.forEach((ev, idx) => {
      const x = xOf(ev.ts);
      const isLast = idx === events.length - 1;
      const nextEv = events[idx + 1];
      const color = isLast && !isClosed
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
      const tipHtml = buildEventTooltip(ev, isLast, nextEv, nowMs, isClosed);

      const group = [];
      if (chosenTier > 0) {
        group.push(
          `<line x1="${x}" y1="${axisY - 6}" x2="${x}" y2="${labelY + 3}" stroke="rgba(148, 163, 184, 0.55)" stroke-width="1" stroke-dasharray="2,2" />`
        );
      }
      if (isLast && !isClosed) {
        group.push(`<circle cx="${x}" cy="${axisY}" r="11" fill="rgba(239, 68, 68, 0.18)" />`);
      }
      if (ev.isLateReturn) {
        group.push(
          `<polygon points="${x},${axisY - 7} ${x + 7},${axisY} ${x},${axisY + 7} ${x - 7},${axisY}" fill="${color}" stroke="#ffffff" stroke-width="1.5" />`
        );
      } else {
        group.push(
          `<circle cx="${x}" cy="${axisY}" r="${isLast && !isClosed ? 6.5 : 5.5}" fill="${color}" stroke="#ffffff" stroke-width="1.5" />`
        );
      }
      group.push(
        `<text x="${x}" y="${labelY}" text-anchor="middle" fill="${color}" font-size="11.5" font-weight="700">${numLabel}</text>`
      );

      parts.push(`<g class="mpvr-marker" data-tip="${tipHtml}">${group.join('')}</g>`);
    });

    parts.push(
      `<line x1="${nowX}" y1="22" x2="${nowX}" y2="${chartH - padB}" stroke="${isClosed ? 'rgba(100, 116, 139, 0.45)' : 'rgba(239, 68, 68, 0.45)'}" stroke-dasharray="3,3" />`
    );
    parts.push(
      `<text x="${nowX}" y="16" text-anchor="middle" fill="${isClosed ? '#64748b' : '#dc2626'}" font-size="10">${isClosed ? '休診' : '現在'} ${formatTimeHM(nowMs)}</text>`
    );

    svg.setAttribute('width', String(chartW));
    svg.setAttribute('height', String(chartH));
    svg.setAttribute('viewBox', `0 0 ${chartW} ${chartH}`);
    svg.innerHTML = parts.join('');
  }

  function renderVerticalSvg(svg, w, h, events, nowMs, myNum, leadCount, pred, hasActiveTarget, isClosed, upcomingPreds = []) {
    const padT = 26;
    const padB = 34;
    const axisX = 66;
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
      upcomingPreds,
      pxPerEvent: 34
    });

    const chartH = scale.totalCanvasSpan;
    const yOf = scale.posOf;
    const nowY = scale.nowPos;
    const parts = [];

    const histTickCount = Math.max(3, Math.min(12, Math.floor(scale.desiredHistPx / 66)));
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

    parts.push(
      `<line x1="${axisX}" y1="${padT}" x2="${axisX}" y2="${chartH - padB + 8}" stroke="#cbd5e1" stroke-width="2" />`
    );

    let maxPredictedLabelY = nowY;
    if (scale.hasTargetFuture && myNum !== null) {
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
        `<strong>🎯 我的號碼 #${myNum}</strong><br/>預估到號：${pred.etaTimeStr}（約 ${pred.expectedMin} 分）<br/>綠色區間：${formatTimeHM(pred.minTs)} ~ ${formatTimeHM(pred.maxTs)}（${pred.minMin}~${pred.maxMin} 分，待補過號 ${pred.activeLateCount} 人／最多插 ${pred.maxLateSlots} 位）${pred.leaveTimeStr ? `<br/>建議出門：${pred.leaveTimeStr}（通勤+緩衝 ${pred.commuteMin} 分）` : ''}`
      );
      if (pred.leaveTs && pred.leaveTs > nowMs && pred.leaveTs < pred.etaTs) {
        const leaveY = yOf(pred.leaveTs);
        const leaveTip = escapeHtmlAttr(
          `<strong>🚶 建議出門時刻 ${pred.leaveTimeStr}</strong><br/>距離出發約 ${pred.leaveInMin} 分鐘（通勤+緩衝 ${pred.commuteMin} 分）`
        );
        parts.push(
          `<g class="mpvr-marker" data-tip="${leaveTip}"><circle cx="${axisX}" cy="${leaveY}" r="5.5" fill="#7c3aed" stroke="#ffffff" stroke-width="1.5" /><text x="${axisX + 18}" y="${leaveY + 4}" fill="#6d28d9" font-size="10.5" font-weight="700">🚶 建議出門 (${pred.leaveTimeStr})</text></g>`
        );
      }
      parts.push(
        `<g class="mpvr-marker" data-tip="${etaTip}"><circle cx="${axisX}" cy="${etaY}" r="7" fill="#10b981" stroke="#ffffff" stroke-width="2" /><text x="${axisX + 18}" y="${etaY + 4}" fill="#047857" font-size="11.5" font-weight="700">🎯 #${myNum} (約 ${pred.etaTimeStr})</text></g>`
      );
      parts.push(
        `<text x="${axisX - 12}" y="${etaY + 4}" text-anchor="end" fill="#059669" font-size="10.5" font-weight="600">${pred.etaTimeStr}</text>`
      );
    }

    // 預估後續號碼位置可視化（直式）
    if (upcomingPreds.length > 0) {
      const lastUpY = yOf(upcomingPreds[upcomingPreds.length - 1].ts);
      if (!scale.hasTargetFuture) {
        parts.push(
          `<line x1="${axisX}" y1="${nowY}" x2="${axisX}" y2="${lastUpY}" stroke="#0284c7" stroke-width="2" stroke-dasharray="4,4" />`
        );
      }
      let lastUpLabelY = nowY + 10;
      upcomingPreds.forEach((up) => {
        const uy = yOf(up.ts);
        let labelY = Math.max(uy, lastUpLabelY + 15);
        // 若接近目標號碼 Y 座標就稍微避開
        if (scale.hasTargetFuture && Math.abs(labelY - yOf(pred.etaTs)) < 15) {
          labelY = yOf(pred.etaTs) - 16;
        }
        lastUpLabelY = labelY;
        maxPredictedLabelY = Math.max(maxPredictedLabelY, labelY + 10);
        const upTip = escapeHtmlAttr(
          `<strong>🔮 預測 #${up.num}</strong><br/>預估叫號：${formatTimeHM(up.ts)}（約 ${up.minFromNow} 分後）`
        );
        parts.push(
          `<g class="mpvr-marker" data-tip="${upTip}"><circle cx="${axisX}" cy="${uy}" r="5" fill="#ffffff" stroke="#0284c7" stroke-width="1.8" stroke-dasharray="2.5,1.5" /><text x="${axisX + 18}" y="${labelY + 4}" fill="#0369a1" font-size="10.5" font-weight="600">🔮 #${up.num} (${formatTimeHM(up.ts)})</text></g>`
        );
      });
    }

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

    let lastLabelY = -Infinity;
    const minRowHeight = 18;

    events.forEach((ev, idx) => {
      const y = yOf(ev.ts);
      const isLast = idx === events.length - 1;
      const nextEv = events[idx + 1];
      const durSec = nextEv
        ? ev.durationSec ?? (nextEv.ts - ev.ts) / 1000
        : ev.durationSec ?? (isClosed ? null : (nowMs - ev.ts) / 1000);
      const color = isLast && !isClosed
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

      const tipHtml = buildEventTooltip(ev, isLast, nextEv, nowMs, isClosed);
      const group = [];

      if (Math.abs(labelY - y) > 2) {
        group.push(
          `<line x1="${axisX + 6}" y1="${y}" x2="${axisX + 16}" y2="${labelY}" stroke="rgba(148, 163, 184, 0.55)" stroke-width="1" stroke-dasharray="2,2" />`
        );
      }

      if (isLast && !isClosed) {
        group.push(`<circle cx="${axisX}" cy="${y}" r="11" fill="rgba(239, 68, 68, 0.18)" />`);
      }

      if (ev.isLateReturn) {
        group.push(
          `<polygon points="${axisX},${y - 7} ${axisX + 7},${y} ${axisX},${y + 7} ${axisX - 7},${y}" fill="${color}" stroke="#ffffff" stroke-width="1.5" />`
        );
      } else {
        group.push(
          `<circle cx="${axisX}" cy="${y}" r="${isLast && !isClosed ? 6.5 : 5.5}" fill="${color}" stroke="#ffffff" stroke-width="1.5" />`
        );
      }

      const tag = ev.isLateReturn
        ? `#${ev.num}過`
        : ev.isQuickSkip
          ? `#${ev.num}跳`
          : `#${ev.num}`;
      const durText = durSec !== null && durSec >= 1 ? ` · ${formatDurationShort(durSec)}` : '';
      group.push(
        `<text x="${axisX + 18}" y="${labelY + 4}" fill="${color}" font-size="11.5" font-weight="700">${tag} ${formatTimeHM(ev.ts)}${durText}</text>`
      );

      parts.push(`<g class="mpvr-marker" data-tip="${tipHtml}">${group.join('')}</g>`);
    });

    parts.push(
      `<line x1="${axisX - 10}" y1="${nowY}" x2="${chartW - 10}" y2="${nowY}" stroke="${isClosed ? 'rgba(100, 116, 139, 0.45)' : 'rgba(239, 68, 68, 0.45)'}" stroke-dasharray="3,3" />`
    );
    parts.push(
      `<text x="${chartW - 12}" y="${nowY - 4}" text-anchor="end" fill="${isClosed ? '#64748b' : '#dc2626'}" font-size="10">${isClosed ? '休診' : '現在'} ${formatTimeHM(nowMs)}</text>`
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
        width: 356px;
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
        padding: 3px 7px;
        font-size: 11.5px;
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
        gap: 8px;
        padding: 9px 10px;
        background: #0f172a;
        color: #ffffff;
        user-select: none;
      }
      .mpvr-chart-title {
        font-weight: 600;
        font-size: 13px;
        white-space: nowrap;
      }
      .mpvr-chart-controls {
        display: flex;
        align-items: center;
        gap: 5px;
        flex-wrap: wrap;
      }
      .mpvr-zoom-group {
        display: inline-flex;
        align-items: center;
        gap: 2px;
      }
      .mpvr-chart-body {
        flex: 1;
        min-height: 0;
        display: flex;
        flex-direction: column;
        padding: 10px 12px;
        gap: 8px;
      }
      .mpvr-chart-top-row {
        display: flex;
        align-items: center;
        justify-content: space-between;
        gap: 8px;
        flex-wrap: wrap;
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
      .mpvr-slot-badge {
        display: inline-flex;
        align-items: center;
        padding: 2px 8px;
        border-radius: 999px;
        background: #e2e8f0;
        color: #1e293b;
        font-size: 11.5px;
        font-weight: 700;
        white-space: nowrap;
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
        cursor: pointer;
      }
      .mpvr-late-chip:hover {
        background: #fde68a;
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
        gap: 3px;
      }
      .mpvr-pace-badge {
        display: inline-block;
        font-size: 10.5px;
        font-weight: 600;
        padding: 1px 6px;
        border-radius: 999px;
        margin-left: 4px;
      }
      .mpvr-pace-badge.fast { background: #dcfce7; color: #166534; }
      .mpvr-pace-badge.slow { background: #fee2e2; color: #991b1b; }
      .mpvr-pace-badge.normal { background: #e2e8f0; color: #334155; }
      .mpvr-chart-canvas-wrap {
        flex: 1;
        min-height: 200px;
        overscroll-behavior: contain;
        border: 1px solid #e2e8f0;
        border-radius: 8px;
        background: #ffffff;
        cursor: grab;
        user-select: none;
      }
      .mpvr-chart-canvas-wrap.dragging {
        cursor: grabbing;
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
      .mpvr-toggle-on {
        background: #0284c7 !important;
        color: #ffffff !important;
        font-weight: 600;
      }
      .mpvr-toggle-on:hover {
        background: #0369a1 !important;
      }
      .mpvr-chart-svg {
        display: block;
      }
      .mpvr-chart-legend {
        display: flex;
        flex-wrap: wrap;
        gap: 8px;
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
      .mpvr-lg-dot.future { background: #ffffff; border: 1.8px dashed #0284c7; }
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
      .mpvr-btn-sm {
        padding: 4px 8px;
        font-size: 11.5px;
        border-radius: 6px;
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
      .mpvr-num-input, .mpvr-text-input {
        padding: 3px 6px;
        border: 1px solid #d1d5db;
        border-radius: 6px;
        font-size: 12px;
        background: #ffffff;
        color: #111827;
      }
      .mpvr-num-input {
        width: 72px;
      }
      .mpvr-text-input {
        width: 100%;
      }
      .mpvr-cloud-grid {
        display: flex;
        flex-direction: column;
        gap: 6px;
        font-size: 11.5px;
      }
      .mpvr-cloud-row {
        display: flex;
        gap: 6px;
        align-items: center;
      }
      .mpvr-cloud-status {
        font-size: 11px;
        color: #475569;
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
        max-height: 82px;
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
        gap: 6px;
      }
      .mpvr-stall-warn {
        color: #b45309;
        font-weight: 600;
      }
      .mpvr-eta-leave {
        font-size: 11px;
        font-weight: 700;
        color: #6d28d9;
      }
      .mpvr-eta-leave.urgent {
        color: #dc2626;
      }

      /* Historical Analytics Modal */
      #mpvr-analytics-backdrop {
        position: fixed;
        inset: 0;
        background: rgba(15, 23, 42, 0.55);
        z-index: 1000002;
        display: flex;
        align-items: center;
        justify-content: center;
        padding: 16px;
        font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", "Microsoft JhengHei", "Noto Sans TC", sans-serif;
      }
      .mpvr-analytics-modal {
        background: #ffffff;
        border-radius: 14px;
        width: 560px;
        max-width: 100%;
        max-height: 88vh;
        display: flex;
        flex-direction: column;
        overflow: hidden;
        box-shadow: 0 20px 50px rgba(0, 0, 0, 0.28);
        color: #1e293b;
      }
      .mpvr-analytics-header {
        display: flex;
        align-items: center;
        justify-content: space-between;
        padding: 12px 16px;
        background: #0f172a;
        color: #ffffff;
        font-weight: 700;
        font-size: 14px;
      }
      .mpvr-analytics-body {
        padding: 14px 16px;
        overflow-y: auto;
        display: flex;
        flex-direction: column;
        gap: 12px;
      }
      .mpvr-analytics-kpis {
        display: grid;
        grid-template-columns: repeat(4, 1fr);
        gap: 8px;
      }
      .mpvr-kpi-card {
        background: #f8fafc;
        border: 1px solid #e2e8f0;
        border-radius: 8px;
        padding: 8px;
        text-align: center;
      }
      .mpvr-kpi-label {
        font-size: 11px;
        color: #64748b;
      }
      .mpvr-kpi-val {
        font-size: 15px;
        font-weight: 700;
        color: #0f172a;
        margin-top: 2px;
      }
      .mpvr-heatmap-table {
        width: 100%;
        border-collapse: collapse;
        font-size: 12px;
        text-align: center;
      }
      .mpvr-heatmap-table th, .mpvr-heatmap-table td {
        border: 1px solid #e2e8f0;
        padding: 6px 5px;
      }
      .mpvr-heatmap-table th {
        background: #f1f5f9;
        color: #334155;
        font-weight: 700;
      }
      .mpvr-hm-empty {
        color: #cbd5e1;
        background: #fafafa;
      }
      .mpvr-hm-fast {
        background: #dcfce7;
        color: #166534;
      }
      .mpvr-hm-mid {
        background: #f1f5f9;
        color: #1e293b;
      }
      .mpvr-hm-slow {
        background: #fee2e2;
        color: #991b1b;
      }
      .mpvr-hm-sub {
        display: block;
        font-size: 10px;
        opacity: 0.78;
      }

      /* v3.0 Heartbeat, Confidence & Reason Badges */
      .mpvr-conf-badge {
        display: inline-block;
        font-size: 10.5px;
        font-weight: 600;
        padding: 1px 6px;
        border-radius: 999px;
        margin-left: 4px;
      }
      .mpvr-conf-badge.high { background: #dcfce7; color: #166534; }
      .mpvr-conf-badge.mid { background: #fef3c7; color: #92400e; }
      .mpvr-conf-badge.low { background: #e2e8f0; color: #475569; }
      .mpvr-reason-pill {
        display: inline-block;
        font-size: 11px;
        font-weight: 600;
        color: #4338ca;
        background: #eef2ff;
        border: 1px solid #c7d2fe;
        border-radius: 6px;
        padding: 1px 7px;
      }
      .mpvr-hb-row {
        display: flex;
        align-items: center;
        gap: 7px;
        margin-top: 2px;
        font-size: 11px;
      }
      .mpvr-hb-label {
        font-weight: 700;
        white-space: nowrap;
      }
      .mpvr-hb-track {
        flex: 1;
        min-width: 60px;
        height: 6px;
        background: #e2e8f0;
        border-radius: 999px;
        overflow: hidden;
      }
      .mpvr-hb-fill {
        height: 100%;
        width: 0%;
        background: #3b82f6;
        border-radius: 999px;
        transition: width 0.5s linear, background-color 0.3s ease;
      }
      .mpvr-hb-text {
        font-variant-numeric: tabular-nums;
        color: #475569;
        white-space: nowrap;
      }
      .mpvr-hb-status {
        font-weight: 700;
        white-space: nowrap;
      }

      /* v3.0 Zen Dashboard Overlay */
      #mpvr-zen-backdrop {
        display: none;
        position: fixed;
        inset: 0;
        z-index: 999990;
        background: #f1f5f9;
      }
      #mpvr-zen-hero {
        display: none;
        position: fixed;
        top: 14px;
        left: 14px;
        right: 14px;
        height: 108px;
        z-index: 999997;
        border-radius: 14px;
        padding: 14px 18px;
        background: #ffffff;
        border: 1px solid #cbd5e1;
        box-shadow: 0 10px 28px rgba(15, 23, 42, 0.12);
        align-items: center;
        justify-content: space-between;
        gap: 16px;
        font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", "Microsoft JhengHei", "Noto Sans TC", sans-serif;
      }
      body.mpvr-zen-mode #mpvr-zen-backdrop {
        display: block;
      }
      body.mpvr-zen-mode #mpvr-zen-hero {
        display: flex;
      }
      body.mpvr-zen-mode #mpvr-chart-root {
        top: 134px;
        left: 14px;
        right: 386px;
        bottom: 14px;
      }
      body.mpvr-zen-mode .mpvr-chart-card {
        width: 100%;
        max-width: 100%;
      }
      body.mpvr-zen-mode #mpvr-root {
        top: 134px;
        bottom: 14px;
        right: 14px;
      }
      body.mpvr-zen-mode .mpvr-card {
        height: 100%;
        max-height: 100%;
      }
      .mpvr-zen-left {
        display: flex;
        align-items: center;
        gap: 16px;
        min-width: 0;
        flex: 1;
      }
      .mpvr-zen-num-box {
        background: #0f172a;
        color: #ffffff;
        border-radius: 12px;
        padding: 8px 16px;
        text-align: center;
        min-width: 108px;
        flex-shrink: 0;
      }
      .mpvr-zen-room {
        font-size: 11px;
        color: #93c5fd;
        font-weight: 600;
      }
      .mpvr-zen-num {
        font-size: 30px;
        font-weight: 800;
        line-height: 1.1;
      }
      .mpvr-zen-action {
        display: flex;
        flex-direction: column;
        gap: 4px;
        min-width: 0;
        flex: 1;
      }
      .mpvr-zen-badge {
        display: inline-flex;
        align-items: center;
        width: fit-content;
        font-size: 11.5px;
        font-weight: 700;
        padding: 2px 9px;
        border-radius: 999px;
      }
      .mpvr-zen-badge.calm { background: #dcfce7; color: #166534; }
      .mpvr-zen-badge.prep { background: #fef3c7; color: #92400e; }
      .mpvr-zen-badge.leave { background: #ffedd5; color: #c2410c; }
      .mpvr-zen-badge.urgent { background: #fee2e2; color: #b91c1c; }
      .mpvr-zen-badge.idle, .mpvr-zen-badge.closed { background: #e2e8f0; color: #334155; }
      .mpvr-zen-headline {
        font-size: 18px;
        font-weight: 800;
        color: #0f172a;
        white-space: nowrap;
        overflow: hidden;
        text-overflow: ellipsis;
      }
      .mpvr-zen-subline {
        font-size: 12px;
        color: #475569;
        display: flex;
        align-items: center;
        gap: 8px;
        flex-wrap: wrap;
      }
      .mpvr-zen-right {
        display: flex;
        flex-direction: column;
        align-items: flex-end;
        gap: 8px;
        flex-shrink: 0;
      }
      .mpvr-zen-btns {
        display: flex;
        gap: 6px;
      }
      .mpvr-zen-btn {
        border: 1px solid #cbd5e1;
        background: #f8fafc;
        color: #1e293b;
        border-radius: 8px;
        padding: 5px 10px;
        font-size: 12px;
        font-weight: 600;
        cursor: pointer;
      }
      .mpvr-zen-btn:hover {
        background: #e2e8f0;
      }

      /* v3.0 Completion Summary Card */
      #mpvr-complete-toast {
        position: fixed;
        top: 18px;
        left: 50%;
        transform: translateX(-50%);
        z-index: 1000003;
        background: #0f172a;
        color: #f8fafc;
        border: 1px solid #334155;
        border-radius: 14px;
        padding: 14px 18px;
        box-shadow: 0 18px 40px rgba(0, 0, 0, 0.35);
        display: flex;
        flex-direction: column;
        gap: 8px;
        min-width: 320px;
        max-width: calc(100vw - 32px);
        font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", "Microsoft JhengHei", "Noto Sans TC", sans-serif;
      }

      /* v3.0 Dark Theme */
      body.mpvr-dark #mpvr-zen-backdrop {
        background: #020617;
      }
      body.mpvr-dark #mpvr-zen-hero,
      body.mpvr-dark .mpvr-card,
      body.mpvr-dark .mpvr-chart-card,
      body.mpvr-dark .mpvr-analytics-modal {
        background: #0f172a;
        border-color: #334155;
        color: #f1f5f9;
      }
      body.mpvr-dark .mpvr-zen-headline {
        color: #f8fafc;
      }
      body.mpvr-dark .mpvr-zen-subline,
      body.mpvr-dark .mpvr-pace-line,
      body.mpvr-dark .mpvr-room-sub,
      body.mpvr-dark .mpvr-footer,
      body.mpvr-dark .mpvr-hb-text,
      body.mpvr-dark .mpvr-chart-legend,
      body.mpvr-dark .mpvr-cloud-status {
        color: #94a3b8;
      }
      body.mpvr-dark .mpvr-section,
      body.mpvr-dark .mpvr-chart-summary,
      body.mpvr-dark .mpvr-kpi-card {
        background: #1e293b;
        border-color: #334155;
        color: #e2e8f0;
      }
      body.mpvr-dark .mpvr-section-title,
      body.mpvr-dark .mpvr-kpi-val {
        color: #e2e8f0;
      }
      body.mpvr-dark .mpvr-chart-canvas-wrap {
        background: #0b1220;
        border-color: #334155;
      }
      body.mpvr-dark .mpvr-num-input,
      body.mpvr-dark .mpvr-text-input,
      body.mpvr-dark .mpvr-btn-secondary,
      body.mpvr-dark .mpvr-zen-btn,
      body.mpvr-dark .mpvr-chart-tab {
        background: #1e293b;
        border-color: #475569;
        color: #f1f5f9;
      }
      body.mpvr-dark .mpvr-chart-tab.active {
        background: #2563eb;
        border-color: #2563eb;
        color: #ffffff;
      }
      body.mpvr-dark .mpvr-late-bar {
        background: #292111;
        border-color: #854d0e;
      }
      body.mpvr-dark .mpvr-late-title {
        color: #fcd34d;
      }
      body.mpvr-dark .mpvr-eta-box {
        background: #172554;
        border-color: #1d4ed8;
        color: #dbeafe;
      }
      body.mpvr-dark .mpvr-eta-meta {
        color: #93c5fd;
      }
      body.mpvr-dark .mpvr-log-entry {
        background: #0f172a;
        color: #e2e8f0;
      }
      body.mpvr-dark .mpvr-slot-badge {
        background: #334155;
        color: #f1f5f9;
      }
      body.mpvr-dark .mpvr-hb-track {
        background: #334155;
      }
      body.mpvr-dark .mpvr-heatmap-table th {
        background: #1e293b;
        color: #e2e8f0;
        border-color: #334155;
      }
      body.mpvr-dark .mpvr-heatmap-table td {
        border-color: #334155;
      }
      body.mpvr-dark .mpvr-hm-empty {
        background: #0f172a;
        color: #475569;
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

  // ---------- Tab Title Countdown & Dynamic Canvas Favicon Badge ----------
  function getPrimaryTrackedRoom() {
    const selectedWithTarget = discoveredRooms.find(
      (r) => config.rooms[r.id]?.selected && parseCallNumber(config.rooms[r.id]?.myNumber) !== null
    );
    if (selectedWithTarget) return selectedWithTarget;
    const chartRoom = discoveredRooms.find((r) => r.id === config.chartRoomId);
    if (chartRoom) return chartRoom;
    return discoveredRooms.find((r) => config.rooms[r.id]?.selected) || discoveredRooms[0] || null;
  }

  function setDynamicFavicon(text, bgColor) {
    const key = `${text}|${bgColor}`;
    if (key === lastFaviconKey) return;
    lastFaviconKey = key;
    try {
      const canvas = document.createElement('canvas');
      canvas.width = 32;
      canvas.height = 32;
      const ctx = canvas.getContext('2d');
      if (!ctx) return;

      ctx.fillStyle = bgColor;
      ctx.beginPath();
      ctx.roundRect(1, 1, 30, 30, 8);
      ctx.fill();

      ctx.fillStyle = '#ffffff';
      ctx.textAlign = 'center';
      ctx.textBaseline = 'middle';
      const fontSize = text.length >= 3 ? 13 : text.length === 2 ? 17 : 20;
      ctx.font = `700 ${fontSize}px -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif`;
      ctx.fillText(text, 16, 17);

      let link = document.querySelector('link[rel*="icon"][data-mpvr-favicon="1"]');
      if (!link) {
        document.querySelectorAll('link[rel*="icon"]').forEach((el) => el.remove());
        link = document.createElement('link');
        link.rel = 'icon';
        link.type = 'image/png';
        link.setAttribute('data-mpvr-favicon', '1');
        document.head.appendChild(link);
      }
      link.href = canvas.toDataURL('image/png');
    } catch (_) {}
  }

  function updateTabTitleAndFavicon() {
    const room = getPrimaryTrackedRoom();
    if (!room) return;

    const tl = timelineStore[room.id];
    const isClosed = Boolean((tl && tl.isClosed) || room.lastNum === null);
    const roomCfg = config.rooms[room.id] || {};
    const myNum = parseCallNumber(roomCfg.myNumber);
    const leadCount = getLeadCount();
    const baseNum = tl && tl.highWaterMark !== null ? tl.highWaterMark : room.lastNum;

    if (isClosed) {
      const preOpen = isPreOpenRaw(room.lastRaw);
      document.title = `[${preOpen ? '開診預備' : '休診'}] ${room.speechName} - ${originalDocTitle}`;
      setDynamicFavicon(preOpen ? '0' : '--', preOpen ? '#d97706' : '#64748b');
      return;
    }

    if (myNum !== null && baseNum !== null) {
      const rem = myNum - baseNum;
      if (rem === 0) {
        document.title = `[🔔已到號!] ${room.speechName} #${room.lastNum}`;
        setDynamicFavicon('到', '#dc2626');
      } else if (rem < 0) {
        document.title = `[已過號] ${room.speechName} #${room.lastNum} (目標#${myNum})`;
        setDynamicFavicon('過', '#dc2626');
      } else {
        const pred = predictWaitTime(room.id, rem);
        const etaPart = pred && pred.ready ? ` 約${pred.expectedMin}分` : '';
        const urgentLeave = pred && pred.ready && pred.leaveInMin !== null && pred.leaveInMin <= 0;
        const prefix = urgentLeave ? '🚶該出門!' : `剩${rem}號${etaPart}`;
        document.title = `[${prefix}] ${room.speechName} #${room.lastNum}`;
        const badgeColor =
          urgentLeave || rem <= leadCount
            ? '#dc2626'
            : rem <= leadCount + 4
              ? '#d97706'
              : '#2563eb';
        setDynamicFavicon(String(rem > 99 ? '99+' : rem), badgeColor);
      }
      return;
    }

    if (monitoringActive) {
      document.title = `[#${room.lastNum}] ${room.speechName} - 監控中`;
      setDynamicFavicon(String(room.lastNum), '#0f766e');
    } else {
      document.title = `[#${room.lastNum}] ${room.speechName} - ${originalDocTitle}`;
      setDynamicFavicon(String(room.lastNum), '#2563eb');
    }
  }

  // ---------- Document Picture-in-Picture Always-on-Top Mini HUD ----------
  async function togglePipWindow() {
    if (pipWindow && !pipWindow.closed) {
      pipWindow.close();
      pipWindow = null;
      return;
    }
    if (!('documentPictureInPicture' in window)) {
      addLog('目前瀏覽器不支援置頂懸浮窗（需新版 Chrome / Edge）', 'warn');
      alert('目前瀏覽器不支援 Document Picture-in-Picture（請使用新版 Chrome 或 Edge）。');
      return;
    }
    try {
      pipWindow = await window.documentPictureInPicture.requestWindow({
        width: 310,
        height: 142
      });
      pipWindow.document.title = 'Mainpi 看診進度';
      const style = pipWindow.document.createElement('style');
      style.textContent = `
        * { box-sizing: border-box; margin: 0; padding: 0; }
        body {
          font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", "Microsoft JhengHei", "Noto Sans TC", sans-serif;
          background: #0f172a;
          color: #f8fafc;
          padding: 10px 12px;
          display: flex;
          flex-direction: column;
          justify-content: space-between;
          height: 100vh;
          user-select: none;
        }
        .top { display: flex; justify-content: space-between; align-items: center; gap: 6px; }
        .room { font-size: 13px; font-weight: 700; color: #93c5fd; }
        .btn {
          background: rgba(255,255,255,0.14);
          border: none;
          color: #fff;
          border-radius: 6px;
          padding: 3px 8px;
          font-size: 11px;
          cursor: pointer;
        }
        .btn.active { background: #dc2626; }
        .main { display: flex; align-items: baseline; gap: 10px; margin: 4px 0; }
        .cur { font-size: 28px; font-weight: 800; color: #ffffff; letter-spacing: -0.5px; }
        .target { font-size: 13px; color: #cbd5e1; }
        .meta { font-size: 12px; color: #e2e8f0; line-height: 1.4; }
        .leave { color: #c4b5fd; font-weight: 700; }
        .urgent { color: #fca5a5; font-weight: 700; }
      `;
      pipWindow.document.head.appendChild(style);
      pipWindow.document.body.innerHTML = `<div id="mpvr-pip-content"></div>`;
      pipWindow.addEventListener('pagehide', () => {
        pipWindow = null;
        lastPipRenderKey = '';
      });
      lastPipRenderKey = '';
      updatePipWindow();
    } catch (err) {
      addLog(`開啟懸浮窗失敗：${err.message}`, 'warn');
    }
  }

  function updatePipWindow() {
    if (!pipWindow || pipWindow.closed) return;
    const container = pipWindow.document.getElementById('mpvr-pip-content');
    if (!container) return;

    const room = getPrimaryTrackedRoom();
    if (!room) {
      container.innerHTML = `<div class="meta">尚未偵測到診間</div>`;
      return;
    }

    const tl = timelineStore[room.id];
    const isClosed = Boolean((tl && tl.isClosed) || room.lastNum === null);
    const roomCfg = config.rooms[room.id] || {};
    const myNum = parseCallNumber(roomCfg.myNumber);
    const patient = getRoomPatientLabel(room.id);
    const baseNum = tl && tl.highWaterMark !== null ? tl.highWaterMark : room.lastNum;
    const rem = !isClosed && myNum !== null && baseNum !== null ? myNum - baseNum : null;
    const pred = rem !== null && rem > 0 ? predictWaitTime(room.id, rem) : null;
    const pace = getRoomPaceSummary(room.id);

    const pipKey = [
      room.id,
      room.lastRaw || '',
      isClosed ? 1 : 0,
      myNum ?? '',
      patient,
      monitoringActive ? 1 : 0,
      pace.slotLabel || '',
      pace.ready ? pace.avgMinPerNum.toFixed(1) : '',
      pred && pred.ready ? `${pred.etaTimeStr}_${pred.expectedMin}_${pred.minMin}_${pred.maxMin}_${pred.leaveTimeStr ?? ''}_${pred.leaveInMin ?? ''}` : ''
    ].join('|');
    if (pipKey === lastPipRenderKey) return;
    lastPipRenderKey = pipKey;

    let line1 = '';
    let line2 = '';
    if (isClosed) {
      line1 = isPreOpenRaw(room.lastRaw) ? '⏳ 開診預備中（0 號）' : '目前休診（--）';
    } else if (rem !== null) {
      if (rem === 0) {
        line1 = `<span class="urgent">🔔 已到號！請立即報到</span>`;
      } else if (rem < 0) {
        line1 = `<span class="urgent">⚠️ 已過 ${Math.abs(rem)} 號</span>`;
      } else if (pred && pred.ready) {
        line1 = `剩 <strong>${rem}</strong> 號｜預估 <strong>${pred.etaTimeStr}</strong>（約 ${pred.expectedMin} 分）`;
        if (pred.leaveTimeStr) {
          line2 =
            pred.leaveInMin <= 0
              ? `<span class="urgent">🚶 現在該出門了！</span>`
              : `<span class="leave">🚶 建議 ${pred.leaveTimeStr} 出門（約 ${pred.leaveInMin} 分後）</span>`;
        } else {
          line2 = `區間 ${pred.minMin}~${pred.maxMin} 分｜均速 ${pace.avgMinPerNum.toFixed(1)} 分/號`;
        }
      } else {
        line1 = `剩 <strong>${rem}</strong> 號｜學習均速中...`;
      }
    } else {
      line1 = pace.ready
        ? `均速 ${pace.avgMinPerNum.toFixed(1)} 分/號（${pace.slotLabel}）`
        : `${pace.slotLabel}背景學習中`;
    }

    container.innerHTML = `
      <div class="top">
        <span class="room">${escapeHtml(room.speechName)} · ${escapeHtml(pace.slotLabel)}</span>
        <button type="button" id="mpvr-pip-toggle" class="btn ${monitoringActive ? 'active' : ''}">
          ${monitoringActive ? '🔊 語音中' : '🔇 靜音'}
        </button>
      </div>
      <div class="main">
        <span class="cur">${isClosed ? '--' : `#${room.lastNum}`}</span>
        ${myNum !== null ? `<span class="target">${patient ? `${escapeHtml(patient)} ` : ''}目標 #${myNum}</span>` : ''}
      </div>
      <div class="meta">${line1}${line2 ? `<br/>${line2}` : ''}</div>
    `;

    const pipBtn = pipWindow.document.getElementById('mpvr-pip-toggle');
    if (pipBtn) {
      pipBtn.onclick = () => {
        const mainToggle = document.getElementById('mpvr-toggle-btn');
        if (mainToggle) mainToggle.click();
      };
    }
  }

  // ---------- Historical Clinic Analytics Modal (Day × Period Heatmap) ----------
  function closeAnalyticsModal() {
    const el = document.getElementById('mpvr-analytics-backdrop');
    if (el) el.remove();
  }

  function openAnalyticsModal() {
    closeAnalyticsModal();
    const room =
      discoveredRooms.find((r) => r.id === config.chartRoomId) || discoveredRooms[0];
    if (!room) return;

    const hist = historyStats[room.id] || {};
    const pace = getRoomPaceSummary(room.id);
    const overallSec = hist.macroSecPerNum || hist.normalSec || (pace.ready ? pace.avgSecPerNum : null);

    const daysOrder = ['mon', 'tue', 'wed', 'thu', 'fri', 'sat', 'sun'];
    const periodsOrder = ['morning', 'afternoon', 'evening'];
    let fastest = null;
    let slowest = null;

    const rowsHtml = daysOrder
      .map((dk) => {
        const cells = periodsOrder
          .map((pk) => {
            const slot = hist.slots && hist.slots[`${dk}_${pk}`];
            const sec = slot ? slot.macroSecPerNum || slot.normalSec : null;
            const cnt = slot ? slot.totalSamples || 0 : 0;
            if (!sec || cnt <= 0) {
              return `<td class="mpvr-hm-empty">—</td>`;
            }
            const minVal = sec / 60;
            if (cnt >= 3) {
              if (!fastest || sec < fastest.sec) {
                fastest = { label: `${DAY_LABELS[dk]}${PERIOD_LABELS[pk]}`, minVal, sec };
              }
              if (!slowest || sec > slowest.sec) {
                slowest = { label: `${DAY_LABELS[dk]}${PERIOD_LABELS[pk]}`, minVal, sec };
              }
            }
            let cls = 'mpvr-hm-mid';
            if (overallSec) {
              if (sec <= overallSec * 0.88) cls = 'mpvr-hm-fast';
              else if (sec >= overallSec * 1.12) cls = 'mpvr-hm-slow';
            }
            return `<td class="${cls}"><strong>${minVal.toFixed(1)}分</strong><span class="mpvr-hm-sub">${cnt}筆</span></td>`;
          })
          .join('');
        return `<tr><th>${DAY_LABELS[dk]}</th>${cells}</tr>`;
      })
      .join('');

    const insightText =
      fastest && slowest && fastest.label !== slowest.label
        ? `💡 歷史洞察：<strong>${fastest.label}</strong>最順暢（${fastest.minVal.toFixed(1)} 分/號），<strong>${slowest.label}</strong>最容易久候（${slowest.minVal.toFixed(1)} 分/號）。`
        : '💡 持續開頁累積各時段樣本（單時段 ≥ 3 筆）後，將自動標出最快／最慢推薦時段。';

    const backdrop = document.createElement('div');
    backdrop.id = 'mpvr-analytics-backdrop';
    backdrop.innerHTML = `
      <div class="mpvr-analytics-modal">
        <div class="mpvr-analytics-header">
          <span>📊 ${escapeHtml(room.speechName)} 歷史看診速度分析（診所 #${escapeHtml(CLINIC_ID)}）</span>
          <button type="button" class="mpvr-chart-btn" id="mpvr-analytics-close">✕ 關閉</button>
        </div>
        <div class="mpvr-analytics-body">
          <div class="mpvr-analytics-kpis">
            <div class="mpvr-kpi-card">
              <div class="mpvr-kpi-label">累積樣本</div>
              <div class="mpvr-kpi-val">${hist.totalSamples || 0} 筆</div>
            </div>
            <div class="mpvr-kpi-card">
              <div class="mpvr-kpi-label">整體均速</div>
              <div class="mpvr-kpi-val">${overallSec ? `${(overallSec / 60).toFixed(1)} 分` : '—'}</div>
            </div>
            <div class="mpvr-kpi-card">
              <div class="mpvr-kpi-label">跳號 / 過號率</div>
              <div class="mpvr-kpi-val">${pace.ready ? `${pace.skipRatePct}% / ${pace.lateSlotProbPct}%` : '—'}</div>
            </div>
            <div class="mpvr-kpi-card">
              <div class="mpvr-kpi-label">本次回測誤差</div>
              <div class="mpvr-kpi-val">${pace.ready && pace.maeMin !== null ? `±${pace.maeMin.toFixed(1)} 分` : '累積中'}</div>
            </div>
          </div>

          <div style="font-size:12px;color:#334155;background:#f8fafc;border:1px solid #e2e8f0;border-radius:8px;padding:8px 10px;">
            ${insightText}
          </div>

          <table class="mpvr-heatmap-table">
            <thead>
              <tr>
                <th>星期 \\ 診次</th>
                <th>早診</th>
                <th>午診</th>
                <th>晚診</th>
              </tr>
            </thead>
            <tbody>${rowsHtml}</tbody>
          </table>
          <div style="font-size:11px;color:#64748b;">
            綠底＝較整體均速快 ≥12%｜紅底＝較整體均速慢 ≥12%｜灰底＝與平均相近
          </div>
        </div>
      </div>
    `;

    backdrop.addEventListener('click', (e) => {
      if (e.target === backdrop) closeAnalyticsModal();
    });
    document.body.appendChild(backdrop);
    const closeBtn = document.getElementById('mpvr-analytics-close');
    if (closeBtn) closeBtn.addEventListener('click', closeAnalyticsModal);
  }

  // ---------- v3.0 Zen Dashboard, Dark Theme & Completion Summary Card ----------
  function applyThemeAndZenMode() {
    document.body.classList.toggle('mpvr-dark', Boolean(config.darkMode));
    document.body.classList.toggle('mpvr-zen-mode', Boolean(config.zenMode));
    const zenBtn = document.getElementById('mpvr-zen-btn');
    if (zenBtn) zenBtn.classList.toggle('mpvr-toggle-on', Boolean(config.zenMode));
    const darkBtn = document.getElementById('mpvr-dark-btn');
    if (darkBtn) {
      darkBtn.classList.toggle('mpvr-toggle-on', Boolean(config.darkMode));
      darkBtn.textContent = config.darkMode ? '☀️ 淺色' : '🌙 深色';
    }
    if (config.zenMode && config.chartCollapsed) {
      config.chartCollapsed = false;
      const card = document.getElementById('mpvr-chart-card');
      const btn = document.getElementById('mpvr-chart-collapse-btn');
      if (card) card.classList.remove('collapsed');
      if (btn) btn.textContent = '收合';
      saveConfig();
    }
    updateZenHero();
    setTimeout(() => renderTimelineChart(true), 60);
  }

  function toggleZenMode() {
    config.zenMode = !config.zenMode;
    saveConfig();
    applyThemeAndZenMode();
  }

  function toggleDarkMode() {
    config.darkMode = !config.darkMode;
    saveConfig();
    applyThemeAndZenMode();
  }

  function createZenShell() {
    if (!document.getElementById('mpvr-zen-backdrop')) {
      const bg = document.createElement('div');
      bg.id = 'mpvr-zen-backdrop';
      document.body.appendChild(bg);
    }
    if (!document.getElementById('mpvr-zen-hero')) {
      const hero = document.createElement('div');
      hero.id = 'mpvr-zen-hero';
      document.body.appendChild(hero);
    }
    updateZenHero();
  }

  function updateZenHero() {
    if (!config.zenMode || document.hidden) return;
    const hero = document.getElementById('mpvr-zen-hero');
    if (!hero) return;
    const room = getPrimaryTrackedRoom();
    if (!room) {
      if (lastZenHeroKey !== 'empty') {
        lastZenHeroKey = 'empty';
        hero.innerHTML = `<div class="mpvr-zen-headline">正在偵測診間進度...</div>`;
      }
      return;
    }

    const action = computeActionState(room);
    const pace = getRoomPaceSummary(room.id);
    const conf = getPaceConfidence(pace);
    const tl = timelineStore[room.id];
    const isClosed = Boolean((tl && tl.isClosed) || room.lastNum === null);
    const reasonObj = lastEtaReason[room.id];
    const reasonText =
      !isClosed && reasonObj && Date.now() - reasonObj.ts < 20 * 60 * 1000 ? reasonObj.text : '';

    const zenKey = [
      room.id,
      room.lastRaw || '',
      isClosed ? 1 : 0,
      config.darkMode ? 1 : 0,
      action.tone,
      action.badge,
      action.headline,
      action.subline,
      conf.label,
      reasonText,
      pace.slotLabel || ''
    ].join('|');
    if (zenKey === lastZenHeroKey) return;
    lastZenHeroKey = zenKey;

    const reasonPill = reasonText ? `<span class="mpvr-reason-pill">${escapeHtml(reasonText)}</span>` : '';

    hero.innerHTML = `
      <div class="mpvr-zen-left">
        <div class="mpvr-zen-num-box">
          <div class="mpvr-zen-room">${escapeHtml(room.speechName)} · ${escapeHtml(pace.slotLabel)}</div>
          <div class="mpvr-zen-num">${isClosed ? '--' : `#${room.lastNum}`}</div>
        </div>
        <div class="mpvr-zen-action">
          <div style="display:flex;align-items:center;gap:6px;flex-wrap:wrap;">
            <span class="mpvr-zen-badge ${action.tone}">${action.badge}</span>
            <span class="mpvr-conf-badge ${conf.level}">${conf.label}</span>
            ${reasonPill}
          </div>
          <div class="mpvr-zen-headline">${escapeHtml(action.headline)}</div>
          <div class="mpvr-zen-subline">
            <span>${escapeHtml(action.subline)}</span>
            ${!isClosed ? `<span style="margin-left:auto;" data-mpvr-hb-text>--:--</span><span data-mpvr-hb-status style="font-weight:700;"></span>` : ''}
          </div>
        </div>
      </div>
      <div class="mpvr-zen-right">
        <div class="mpvr-zen-btns">
          <button type="button" class="mpvr-zen-btn" id="mpvr-zen-dark-btn">${config.darkMode ? '☀️ 淺色' : '🌙 深色'}</button>
          <button type="button" class="mpvr-zen-btn" id="mpvr-zen-pip-btn">🪟 懸浮窗</button>
          <button type="button" class="mpvr-zen-btn" id="mpvr-zen-exit-btn">✕ 還原原網頁</button>
        </div>
        ${!isClosed ? `<div class="mpvr-hb-track" style="width:210px;"><div class="mpvr-hb-fill" data-mpvr-hb-fill style="width:0%;"></div></div>` : ''}
      </div>
    `;

    const dBtn = document.getElementById('mpvr-zen-dark-btn');
    if (dBtn) dBtn.onclick = toggleDarkMode;
    const pBtn = document.getElementById('mpvr-zen-pip-btn');
    if (pBtn) pBtn.onclick = togglePipWindow;
    const eBtn = document.getElementById('mpvr-zen-exit-btn');
    if (eBtn) eBtn.onclick = toggleZenMode;
    tickHeartbeatUI();
  }

  function showCompletionCard(room, info) {
    const old = document.getElementById('mpvr-complete-toast');
    if (old) old.remove();

    const patient = getRoomPatientLabel(room.id);
    const errText = info.errMin !== null ? `｜原預估誤差僅 ${info.errMin} 分鐘` : '';
    const paceText = info.avgMinPerNum ? `｜今日均速 ${info.avgMinPerNum.toFixed(1)} 分/號` : '';

    const el = document.createElement('div');
    el.id = 'mpvr-complete-toast';
    el.innerHTML = `
      <div style="font-size:15px;font-weight:800;color:#34d399;">
        🎉 ${escapeHtml(room.speechName)} ${patient ? `${escapeHtml(patient)} ` : ''}#${info.myNum} 看診完成！
      </div>
      <div style="font-size:12.5px;color:#e2e8f0;">
        從 #${info.startNum} 等到 #${info.myNum} 共追蹤約 <strong>${info.waitedMin} 分鐘</strong>${errText}${paceText}
      </div>
      <div style="display:flex;gap:8px;justify-content:flex-end;margin-top:4px;">
        <button type="button" class="mpvr-btn mpvr-btn-sm mpvr-btn-primary" id="mpvr-complete-clear">清空我的號碼</button>
        <button type="button" class="mpvr-btn mpvr-btn-sm mpvr-btn-secondary" id="mpvr-complete-close">保留並關閉</button>
      </div>
    `;
    document.body.appendChild(el);

    document.getElementById('mpvr-complete-clear').onclick = () => {
      if (config.rooms[room.id]) {
        config.rooms[room.id].myNumber = '';
        saveConfig();
        renderRoomList();
        renderTimelineChart(true);
        updateTabTitleAndFavicon();
        updatePipWindow();
        updateZenHero();
      }
      el.remove();
    };
    document.getElementById('mpvr-complete-close').onclick = () => el.remove();
  }

  function bindGlobalShortcuts() {
    window.addEventListener('keydown', (e) => {
      const tag = (e.target && e.target.tagName) || '';
      if (tag === 'INPUT' || tag === 'TEXTAREA' || tag === 'SELECT') return;
      if (e.key === 'Escape') {
        closeAnalyticsModal();
        const toast = document.getElementById('mpvr-complete-toast');
        if (toast) toast.remove();
        return;
      }
      if (!e.altKey) return;
      const k = e.key.toLowerCase();
      if (k === 'm') {
        e.preventDefault();
        const btn = document.getElementById('mpvr-toggle-btn');
        if (btn) btn.click();
      } else if (k === 'p') {
        e.preventDefault();
        togglePipWindow();
      } else if (k === 'z') {
        e.preventDefault();
        toggleZenMode();
      } else if (k === 'd') {
        e.preventDefault();
        toggleDarkMode();
      } else if (k === 'f') {
        e.preventDefault();
        chartAutoFollow = true;
        const followBtn = document.getElementById('mpvr-follow-btn');
        if (followBtn) followBtn.style.display = 'none';
        scrollChartToLatest();
      }
    });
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
            <span>🔊 看診語音報號助手 v3.0</span>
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
              <label class="mpvr-radio-label" title="平時安靜不打擾，每 5 號、剩 30/15/10 分鐘與進入提前提醒區時才播報">
                <input type="radio" name="mpvr-mode" value="milestone" ${config.mode === 'milestone' ? 'checked' : ''} />
                <span>里程碑智慧播報（每 5 號／30・15・10 分／靠近時）</span>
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
            <div class="mpvr-inline-row" title="填入「從家裡到診所的通勤時間＋報到緩衝」，自動倒數幾點該出門並到點提醒">
              <span>通勤＋緩衝（自動算幾點出門）：</span>
              <label style="margin:0; font-weight:normal;">
                <input type="number" id="mpvr-commute-input" class="mpvr-num-input" style="width:54px;" min="0" max="180" placeholder="0" value="${config.commuteMin || ''}" /> 分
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
              <span>中文語音人聲：</span>
              <select id="mpvr-voice-select" class="mpvr-text-input" style="width:185px;"></select>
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
            <div class="mpvr-inline-row">
              <label class="mpvr-radio-label" title="在播報語音前先播放 0.2 秒輕柔提示音，喚醒休眠中的藍牙喇叭避免吃字">
                <input type="checkbox" id="mpvr-chime-before-speech" ${config.chimeBeforeSpeech ? 'checked' : ''} />
                <span>語音前輕柔提示音（喚醒藍牙喇叭防吃字）</span>
              </label>
            </div>
            <div class="mpvr-inline-row">
              <label class="mpvr-radio-label" title="即將到號、已到號或該出門時同步發送系統桌面通知">
                <input type="checkbox" id="mpvr-desktop-notify" ${config.desktopNotify ? 'checked' : ''} />
                <span>同步發送系統桌面通知（切視窗也不漏接）</span>
              </label>
            </div>
            <div class="mpvr-inline-row">
              <label class="mpvr-radio-label" title="久無動靜時背景檢查伺服器號碼，若原網頁靜默卡死則自動重整恢復">
                <input type="checkbox" id="mpvr-auto-reload-freeze" ${config.autoReloadOnFreeze ? 'checked' : ''} />
                <span>網頁靜默卡死自動重整自癒</span>
              </label>
            </div>
          </div>

          <div class="mpvr-section">
            <div class="mpvr-section-title" style="cursor:pointer;" id="mpvr-cloud-toggle">
              <span>4. ☁️ 歷史模型雲端同步 &amp; 備份</span>
              <span id="mpvr-cloud-caret">${config.cloudSectionOpen ? '▾' : '▸'}</span>
            </div>
            <div id="mpvr-cloud-body" class="mpvr-cloud-grid" style="display:${config.cloudSectionOpen ? 'flex' : 'none'};">
              <input type="password" id="mpvr-gist-token" class="mpvr-text-input" placeholder="GitHub Token（僅需勾選 gist 權限）" value="${escapeHtml(cloudConfig.token)}" />
              <input type="text" id="mpvr-gist-id" class="mpvr-text-input" placeholder="Gist ID（留空並按「建立並同步」可自動建私密 Gist）" value="${escapeHtml(cloudConfig.gistId)}" />
              <label class="mpvr-radio-label">
                <input type="checkbox" id="mpvr-cloud-autosync" ${cloudConfig.autoSync ? 'checked' : ''} />
                <span>自動雙向同步（開頁拉取、累積跳號後自動上傳）</span>
              </label>
              <div class="mpvr-cloud-row">
                <button type="button" class="mpvr-btn mpvr-btn-secondary mpvr-btn-sm" id="mpvr-cloud-sync-btn">
                  ☁️ ${cloudConfig.gistId ? '立即同步' : '建立並同步'}
                </button>
                <button type="button" class="mpvr-btn mpvr-btn-secondary mpvr-btn-sm" id="mpvr-export-json-btn">
                  匯出 JSON
                </button>
                <button type="button" class="mpvr-btn mpvr-btn-secondary mpvr-btn-sm" id="mpvr-import-json-btn">
                  匯入 JSON
                </button>
                <input type="file" id="mpvr-import-file" accept=".json,application/json" style="display:none;" />
              </div>
              <div class="mpvr-cloud-status" id="mpvr-cloud-status">${escapeHtml(cloudConfig.lastSyncStatus)}</div>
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
    const commuteInput = document.getElementById('mpvr-commute-input');
    const rateInput = document.getElementById('mpvr-rate-input');
    const volInput = document.getElementById('mpvr-vol-input');
    const repeatSelect = document.getElementById('mpvr-repeat-select');
    const voiceSelect = document.getElementById('mpvr-voice-select');
    const mutePageAudioEl = document.getElementById('mpvr-mute-page-audio');
    const chimeBeforeSpeechEl = document.getElementById('mpvr-chime-before-speech');
    const desktopNotifyEl = document.getElementById('mpvr-desktop-notify');
    const autoReloadFreezeEl = document.getElementById('mpvr-auto-reload-freeze');
    populateVoiceSelector();

    const cloudToggle = document.getElementById('mpvr-cloud-toggle');
    const cloudBody = document.getElementById('mpvr-cloud-body');
    const cloudCaret = document.getElementById('mpvr-cloud-caret');
    const tokenInput = document.getElementById('mpvr-gist-token');
    const gistIdInput = document.getElementById('mpvr-gist-id');
    const autoSyncCheck = document.getElementById('mpvr-cloud-autosync');
    const syncBtn = document.getElementById('mpvr-cloud-sync-btn');
    const exportBtn = document.getElementById('mpvr-export-json-btn');
    const importBtn = document.getElementById('mpvr-import-json-btn');
    const importFile = document.getElementById('mpvr-import-file');

    const toggleCollapse = () => {
      config.collapsed = !config.collapsed;
      card.classList.toggle('collapsed', config.collapsed);
      collapseBtn.textContent = config.collapsed ? '展開' : '收合';
      saveConfig();
    };

    header.addEventListener('click', toggleCollapse);

    cloudToggle.addEventListener('click', () => {
      config.cloudSectionOpen = !config.cloudSectionOpen;
      cloudBody.style.display = config.cloudSectionOpen ? 'flex' : 'none';
      cloudCaret.textContent = config.cloudSectionOpen ? '▾' : '▸';
      saveConfig();
    });

    tokenInput.addEventListener('change', () => {
      cloudConfig.token = tokenInput.value.trim();
      saveCloudConfig();
    });

    gistIdInput.addEventListener('change', () => {
      cloudConfig.gistId = gistIdInput.value.trim();
      syncBtn.textContent = cloudConfig.gistId ? '☁️ 立即同步' : '☁️ 建立並同步';
      saveCloudConfig();
    });

    autoSyncCheck.addEventListener('change', () => {
      cloudConfig.autoSync = autoSyncCheck.checked;
      saveCloudConfig();
    });

    syncBtn.addEventListener('click', () => {
      cloudConfig.token = tokenInput.value.trim();
      cloudConfig.gistId = gistIdInput.value.trim();
      saveCloudConfig();
      syncWithGist({ createIfMissing: true, silent: false });
    });

    exportBtn.addEventListener('click', exportHistoryJson);
    importBtn.addEventListener('click', () => importFile.click());
    importFile.addEventListener('change', () => {
      if (importFile.files && importFile.files[0]) {
        importHistoryJsonFile(importFile.files[0]);
        importFile.value = '';
      }
    });

    toggleBtn.addEventListener('click', () => {
      monitoringActive = !monitoringActive;
      updateMonitoringUI();

      if (monitoringActive) {
        claimVoiceLock();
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
        releaseVoiceLock();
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
      if (!confirm('確定要清除本機累積的歷史看診速度與今日時間軸紀錄嗎？')) return;
      historyStats = {};
      sessionStats = {};
      timelineStore = {};
      saveHistoryStats(true);
      saveTimelineStore(true);
      const nowMs = Date.now();
      discoveredRooms.forEach((r) => {
        ensureRoomSessionStats(r.id, r.lastNum, nowMs);
        ensureRoomTimeline(r.id, r.lastNum, nowMs);
      });
      updateRoomBadges();
      renderTimelineChart(true);
      updateTabTitleAndFavicon();
      updatePipWindow();
      addLog('已重設本機歷史速度與時間軸紀錄', 'info');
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
      renderTimelineChart(true);
      updateTabTitleAndFavicon();
      updatePipWindow();
      updateZenHero();
    });

    commuteInput.addEventListener('input', () => {
      const parsed = parseInt(commuteInput.value, 10);
      config.commuteMin = Number.isFinite(parsed) ? clamp(parsed, 0, 180) : 0;
      leaveAlertedKeys.clear();
      saveConfig();
      updateRoomBadges();
      renderTimelineChart(true);
      updateTabTitleAndFavicon();
      updatePipWindow();
      updateZenHero();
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

    if (voiceSelect) {
      voiceSelect.addEventListener('change', () => {
        config.voiceName = voiceSelect.value;
        saveConfig();
      });
    }

    mutePageAudioEl.addEventListener('change', () => {
      config.mutePageAudio = mutePageAudioEl.checked;
      saveConfig();
      applyDomAudioMute();
    });

    chimeBeforeSpeechEl.addEventListener('change', () => {
      config.chimeBeforeSpeech = chimeBeforeSpeechEl.checked;
      saveConfig();
    });

    desktopNotifyEl.addEventListener('change', () => {
      config.desktopNotify = desktopNotifyEl.checked;
      saveConfig();
      if (config.desktopNotify && 'Notification' in window && Notification.permission === 'default') {
        Notification.requestPermission().catch(() => {});
      }
    });

    if (autoReloadFreezeEl) {
      autoReloadFreezeEl.addEventListener('change', () => {
        config.autoReloadOnFreeze = autoReloadFreezeEl.checked;
        saveConfig();
      });
    }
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
          <label style="margin:0; font-weight:normal; display:flex; align-items:center; gap:4px;">
            我的號碼：
            <input type="number" class="mpvr-num-input mpvr-my-num" style="width:62px;" placeholder="選填" min="1" value="${escapeHtml(roomCfg.myNumber)}" />
            <input type="text" class="mpvr-num-input mpvr-patient-name" style="width:66px;" placeholder="暱稱" maxlength="10" title="家庭成員暱稱（選填，如：爸爸、妹妹），語音與通知會直接呼喊" value="${escapeHtml(roomCfg.patientName || '')}" />
          </label>
          <span class="mpvr-status-tag" data-role="proximity" style="display:none;"></span>
        </div>
        <div class="mpvr-pace-line" data-role="pace"></div>
        <div class="mpvr-eta-box" data-role="eta"></div>
      `;

      const checkEl = item.querySelector('.mpvr-room-check');
      const myNumEl = item.querySelector('.mpvr-my-num');
      const patientEl = item.querySelector('.mpvr-patient-name');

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
        renderTimelineChart(true);
        updateTabTitleAndFavicon();
        updatePipWindow();
        updateZenHero();
      });

      myNumEl.addEventListener('input', () => {
        config.rooms[room.id] = {
          ...(config.rooms[room.id] || {}),
          myNumber: myNumEl.value.trim()
        };
        leaveAlertedKeys.clear();
        milestoneAlertedKeys.clear();
        saveConfig();
        updateNearHint();
        updateRoomBadges();
        renderTimelineChart(true);
        updateTabTitleAndFavicon();
        updatePipWindow();
        updateZenHero();
      });

      if (patientEl) {
        patientEl.addEventListener('input', () => {
          config.rooms[room.id] = {
            ...(config.rooms[room.id] || {}),
            patientName: patientEl.value.trim()
          };
          saveConfig();
          updatePipWindow();
          updateZenHero();
        });
      }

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
      const isClosed = room.lastNum === null;

      if (numBadge) {
        numBadge.textContent = isClosed
          ? isPreOpenRaw(room.lastRaw)
            ? '開診預備（0）'
            : '休診（--）'
          : `目前：${room.lastRaw}`;
        numBadge.classList.toggle('inactive', isClosed);
      }

      const pace = getRoomPaceSummary(room.id);
      if (paceLine) {
        if (pace.ready) {
          paceLine.innerHTML = `均速約 ${pace.avgMinPerNum.toFixed(1)} 分/號（${pace.slotLabel} ${pace.slotHistCount} / 總 ${pace.histCount} 筆）${!isClosed ? formatPaceDeltaBadge(pace.paceDeltaPct) : ''}`;
        } else {
          paceLine.textContent = `均速：${pace.slotLabel}背景學習中（等待有效跳號）`;
        }
      }

      if (proxTag) {
        if (!isClosed && myNum !== null && room.lastNum !== null) {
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
        if (!isClosed && myNum !== null && baseNum !== null && myNum > baseNum) {
          const diff = myNum - baseNum;
          const pred = predictWaitTime(room.id, diff);
          etaBox.style.display = 'flex';
          if (pred && pred.ready) {
            const rangeText =
              pred.minMin === pred.maxMin
                ? `約 ${pred.expectedMin} 分`
                : `${pred.minMin}~${pred.maxMin} 分`;
            const leaveHtml =
              pred.leaveTimeStr !== null
                ? pred.leaveInMin <= 0
                  ? `<div class="mpvr-eta-leave urgent">🚶 現在該出門了！（通勤+緩衝 ${pred.commuteMin} 分）</div>`
                  : `<div class="mpvr-eta-leave">🚶 建議 ${pred.leaveTimeStr} 出門（約 ${pred.leaveInMin} 分後）</div>`
                : '';
            etaBox.innerHTML = `
              <div class="mpvr-eta-main">⏱ 預估等待約 ${pred.expectedMin} 分鐘（約 ${pred.etaTimeStr} 到號）</div>
              ${leaveHtml}
              <div class="mpvr-eta-meta">
                區間 ${rangeText}（待補過號 ${pred.activeLateCount} 人，最多插 ${pred.maxLateSlots} 位）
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
    updateTabTitleAndFavicon();
    updatePipWindow();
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
    if (config.collapsed || document.hidden) return;
    const el = document.getElementById('mpvr-last-check');
    if (!el) return;
    const now = Date.now();
    const anyRoomActive = discoveredRooms.some((r) => r.lastNum !== null);
    const idleMs = now - lastAnyRoomChangeTs;

    if (anyRoomActive && idleMs >= STALL_WARN_MS) {
      const idleMin = Math.floor(idleMs / 60000);
      const probeTxt = freezeProbeStatus ? `｜${freezeProbeStatus}` : '';
      el.innerHTML = `<span class="mpvr-stall-warn" title="超過 15 分鐘無任何診間跳號，系統已背景偵測連線狀態">⚠️ 已 ${idleMin} 分未變動${probeTxt}</span>`;
    } else if (freezeProbeStatus) {
      el.textContent = `${freezeProbeStatus} · ${new Date(now).toTimeString().slice(0, 8)}`;
    } else {
      el.textContent = `檢查：${new Date(now).toTimeString().slice(0, 8)}`;
    }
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
      window.speechSynthesis.addEventListener('voiceschanged', () => {
        refreshVoices();
        populateVoiceSelector();
      });
    }

    injectStyles();
    initVoiceChannel();
    discoverRooms();
    createZenShell();
    createChartPanel();
    createPanel();
    applyThemeAndZenMode();
    bindGlobalShortcuts();
    bindVisibilityLifecycle();
    attachObservers();
    startPolling();
    startHeartbeatTicker();
    checkAllRooms('init');

    if (cloudConfig.autoSync && cloudConfig.token && cloudConfig.gistId) {
      syncWithGist({ createIfMissing: false, silent: true });
    }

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
