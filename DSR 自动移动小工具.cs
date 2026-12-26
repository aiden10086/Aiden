using System;
using System.Collections.Generic;
using System.Globalization;
using System.Linq;
using System.Numerics;
using System.Reflection;
using System.Threading;
using System.Threading.Tasks;
using KodakkuAssist.Module.Draw;
using KodakkuAssist.Module.GameEvent;
using KodakkuAssist.Script;
using Newtonsoft.Json;

namespace DsrAutoMoveOnly
{
    [ScriptType(name: "DSR 自动移动小工具", territorys: [968, 1112], guid: "5d48f21b-8e7c-4a99-b1c2-3d4e5f6a7b8d", version: "1.2.0.0", author: "Adapted",
        note: "基于Karlin和Usami两位老师魔改。需要 PromeRotation GreenMove。P7地火固定绝不去前方（usami）。P5二运索尼沿用 Karlin 横排法求解。P6 十字火要穿的第一轮火球范围改色：第一波十字火用自定义颜色，第二、三波保持原版危险色与位置/延迟；若Karlin绝龙诗绘图脚本也画了 P6 火球范围，请关闭其一避免叠加。")]
    public class DsrAutoMoveOnly
    {
        // ==================== 用户设置：移动参数 ====================
        [UserSetting("启用 PR GreenMove 自动移动")]
        public bool EnableGreenMove { get; set; } = true;
        [UserSetting("PR 移动判定距离")]
        public float GreenMoveTolerance { get; set; } = 0.1f;
        [UserSetting("PR 移动速度倍率")]
        public float GreenMoveSpeedMultiplier { get; set; } = 1.0f;
        [UserSetting("调试日志输出")]
        public bool DebugLog { get; set; } = true;
        [UserSetting("第一波十字火颜色")]
        public ScriptColor FirstCrossColor { get; set; } = new() { V4 = new Vector4(0.2f, 1f, 1f, 1f) };

        // ==================== 用户设置：各机制独立延迟(ms) ====================
        [UserSetting("延迟-P2一运安全区分散(ms)")]
        public int P2SafeDirDelayMs { get; set; } = 0;
        [UserSetting("延迟-P4红蓝Buff置换(ms)")]
        public int P4BuffDelayMs { get; set; } = 0;
        [UserSetting("延迟-P4幻象冲初始就位(ms)")]
        public int P4MirageStandDelayMs { get; set; } = 0;
        [UserSetting("延迟-P4幻象冲回中(ms)")]
        public int P4MirageCenterDelayMs { get; set; } = 0;
        [UserSetting("延迟-P4幻象冲交换(ms)")]
        public int P4MirageSwapDelayMs { get; set; } = 1000;
        [UserSetting("延迟-P5二运索尼(ms)")]
        public int P5SonyDelayMs { get; set; } = 100;
        [UserSetting("延迟-P7地火第0步(ms)")]
        public int P7ExaflareStep0DelayMs { get; set; } = 0;
        [UserSetting("延迟-P7地火第1步(ms)")]
        public int P7ExaflareStep1DelayMs { get; set; } = 0;
        [UserSetting("延迟-P7地火第2步(ms)")]
        public int P7ExaflareStep2DelayMs { get; set; } = 0;

        private enum DsrPhase { Init, P2, P4, P7F1, P7S1, P7N1, P7F2, P7S2, P7N2, P7F3, P7S3, P7E }

        private static readonly Vector3 Center = new(100, 0, 100), EyeCenter = new(90, 0, 100), MirageBase = new(84.5f, 0, 94.5f);
        private const int IntervalMs = 1900, CastMs = 6900, BaseMs = CastMs - 900;
        private static readonly List<int> NeverFrontScore = [2, 100, 50];
        private const int EventWaitTimeoutMs = 30000;

        private DsrPhase _phase = DsrPhase.Init;
        private List<bool> _p2SafeDir = new bool[8].ToList();
        private bool _p2Moved = false;
        private ManualResetEventSlim _thrustEv = new(false), _bladeEv = new(false), _mirageEv = new(false);
        private uint _bossId = 0;
        private DsrExaflare _exaflare = null;

        private bool _p4BuffHandled = false, _p4BuffMoving = false;
        private bool _mirageStandHandled = false, _mirageSwapRunning = false, _warnedIpc = false;
        private bool _p4PrepareToCenter = false;
        private int _p4MirageNum = 0;
        private List<bool> _p4MirageFirstTarget = Enumerable.Repeat(false, 8).ToList();
        private List<int> _p4MiragePos = [];
        private readonly object _lock = new object();
        private int _gen = 0;

        // ==================== P5 二运索尼状态 ====================
        private bool _p5Active = false;
        private bool _p5MoveScheduled = false;
        private int _fireBallCount;
        // 与 Karlin 原脚本一致：用 TargetIcon 事件 Id 的基准值解析索尼图标。
        private int? _firstTargetIcon;
        // 8 名队员按 PartyList 顺序：索尼值（0~3，死宣再 +10）。
        private List<int> _p5sony = NewSonyList();
        private readonly bool[] _p5Doom = new bool[8];
        private readonly Dictionary<int, uint> _p5IconByIndex = new();
        private Vector3 _p5GreekPos = Vector3.Zero;

        public void Init(ScriptAccessory acc)
        {
            // 先递增代次，让旧的等待/延迟任务失效，再重置事件和状态。
            BumpGen(acc, "Init");
            ResetState();
        }

        private void ResetState()
        {
            lock (_lock)
            {
                _phase = DsrPhase.Init;
                _p2SafeDir = new bool[8].ToList();
                _p2Moved = false;
                _bossId = 0;
                _exaflare = null;
                _p4BuffHandled = _p4BuffMoving = _mirageStandHandled = _mirageSwapRunning = _warnedIpc = false;
                _p4PrepareToCenter = false;
                _p4MirageNum = 0;
                _p4MirageFirstTarget = Enumerable.Repeat(false, 8).ToList();
                _p4MiragePos.Clear();

                _p5Active = false;
                _p5MoveScheduled = false;
                _fireBallCount = 0;
                _firstTargetIcon = null;
                _p5sony = NewSonyList();
                Array.Clear(_p5Doom, 0, _p5Doom.Length);
                _p5IconByIndex.Clear();
                _p5GreekPos = Vector3.Zero;

                ResetEv(ref _thrustEv);
                ResetEv(ref _bladeEv);
                ResetEv(ref _mirageEv);
            }
        }

        /// <summary>
        /// 替换为新的未触发事件，并唤醒旧的等待者；不 Dispose，避免和正在 Wait 的线程竞争。
        /// 旧等待者醒来后会被 _gen 检查挡掉。
        /// </summary>
        private static void ResetEv(ref ManualResetEventSlim ev)
        {
            var old = ev;
            ev = new ManualResetEventSlim(false);
            try { old?.Set(); } catch { }
        }

        private int BumpGen(ScriptAccessory acc, string r)
        {
            int g;
            lock (_lock)
            {
                _gen++;
                g = _gen;
                _p5MoveScheduled = false;
            }
            StopMove(acc, r);
            return g;
        }

        private bool IsGen(int g) { lock (_lock) return g == _gen; }
        private int GetGen() { lock (_lock) return _gen; }
        private List<int> GetScoreList() => NeverFrontScore;
        private void Log(ScriptAccessory acc, string msg) { if (DebugLog) acc?.Log.Debug($"[DSR_Move] {msg}"); }

        private Vector3 GetBossPos(ScriptAccessory acc)
        {
            var boss = acc.Data.Objects.FirstOrDefault(x => x.EntityId == _bossId);
            return boss != null ? boss.Position : Center;
        }

        private float GetBossRot(ScriptAccessory acc)
        {
            var boss = acc.Data.Objects.FirstOrDefault(x => x.EntityId == _bossId);
            return boss != null ? boss.Rotation : float.Pi;
        }

        #region P2

        [ScriptMethod(name: "一运阶段记录", eventType: EventTypeEnum.StartCasting, eventCondition: ["ActionId:25555"], userControl: false)]
        public void P2_Record(Event ev, ScriptAccessory acc)
        {
            lock (_lock)
            {
                _phase = DsrPhase.P2;
                _p2SafeDir = new bool[8].ToList();
                _p2Moved = false;
                _firstTargetIcon = null;
                _p5Active = false;
            }
            BumpGen(acc, "P2");
            ResetEv(ref _thrustEv);
        }

        [ScriptMethod(name: "一运冲锋记录", eventType: EventTypeEnum.NpcYell, eventCondition: ["Id:regex:^(378[123])$"], userControl: false)]
        public void P2_DirRecord(Event ev, ScriptAccessory acc)
        {
            if (_phase != DsrPhase.P2) return;
            var dir = ev.SourcePosition().Position2Dirs(Center, 8);
            bool ready;
            lock (_lock)
            {
                _p2SafeDir[dir % 4] = true;
                ready = _p2SafeDir.Count(x => x) == 3;
            }
            if (ready) _thrustEv.Set();
        }

        [ScriptMethod(name: "一运安全区自动移动", eventType: EventTypeEnum.NpcYell, eventCondition: ["Id:3781"], userControl: true)]
        public void P2_AutoMove(Event ev, ScriptAccessory acc)
        {
            if (_phase != DsrPhase.P2) return;
            int gen;
            lock (_lock)
            {
                if (_p2Moved) return;
                gen = _gen;
            }

            var thrustEv = _thrustEv;
            if (!thrustEv.Wait(EventWaitTimeoutMs))
            {
                Log(acc, "P2 冲锋记录超时，放弃自动移动");
                return;
            }
            // 等待期间可能团灭/切图/进入下一阶段，醒来后必须重新确认代次。
            if (!IsGen(gen) || _phase != DsrPhase.P2) return;

            bool[] dirs;
            lock (_lock)
            {
                if (_p2Moved) return;
                _p2Moved = true;
                dirs = _p2SafeDir.ToArray();
            }

            var safeDir = Array.IndexOf(dirs, false);
            if (safeDir < 0) return;
            var myIdx = acc.GetMyIndex();
            var isSt = myIdx % 2 == 1;
            var tCenter = new Vector3(100, 0, 80).RotatePoint(Center, isSt ? safeDir * float.Pi / 4 : (safeDir + 4) * float.Pi / 4);
            List<Vector3> tList = [tCenter, tCenter.PointInOutside(Center, 7.5f), tCenter.RotatePoint(Center, 20f.DegToRad()), tCenter.RotatePoint(Center, -20f.DegToRad())];
            // 【独立延迟】P2SafeDirDelayMs
            DelayedMove(tList[Math.Clamp(myIdx / 2, 0, 3)], P2SafeDirDelayMs, acc, "P2一运");
        }

        [ScriptMethod(name: "一运移动停止", eventType: EventTypeEnum.ActionEffect, eventCondition: ["ActionId:25548"], userControl: false)]
        public void P2_Stop(Event ev, ScriptAccessory acc) { if (_phase == DsrPhase.P2) BumpGen(acc, "P2 End"); }

        #endregion

        #region P4

        [ScriptMethod(name: "P4阶段记录", eventType: EventTypeEnum.StatusAdd, eventCondition: ["StatusID:2748"], userControl: false)]
        public void P4_Record(Event ev, ScriptAccessory acc)
        {
            lock (_lock)
            {
                if (_phase == DsrPhase.P4) return;
                _phase = DsrPhase.P4;
                _p5Active = false;
                _p4BuffHandled = _p4BuffMoving = _mirageStandHandled = _mirageSwapRunning = false;
                _p4PrepareToCenter = false;
                _p4MirageNum = 0;
                _p4MirageFirstTarget = Enumerable.Repeat(false, 8).ToList();
                _p4MiragePos.Clear();
            }
            BumpGen(acc, "P4");
            ResetEv(ref _mirageEv);
        }

        [ScriptMethod(name: "P4红蓝Buff置换", eventType: EventTypeEnum.StatusAdd, eventCondition: ["StatusID:regex:^(277[56])$"], userControl: true)]
        public void P4_BuffMove(Event ev, ScriptAccessory acc)
        {
            if (_phase != DsrPhase.P4 || ev.TargetId() != acc.Data.Me) return;
            lock (_lock)
            {
                if (_p4BuffHandled) return;
                _p4BuffHandled = true;
            }

            var stid = ev.StatusId();
            var myIdx = acc.GetMyIndex();
            var needChange = (myIdx < 4 && stid != 2776) || (myIdx >= 4 && stid != 2775);
            lock (_lock) _p4BuffMoving = needChange;
            if (!needChange) return;

            // 【独立延迟】P4BuffDelayMs
            DelayedMove(Center, P4BuffDelayMs, acc, "P4换Buff");
        }

        [ScriptMethod(name: "P4红蓝Buff停止", eventType: EventTypeEnum.StatusAdd, eventCondition: ["StatusID:regex:^(277[56])$"], userControl: false)]
        public void P4_BuffStop(Event ev, ScriptAccessory acc)
        {
            if (_phase != DsrPhase.P4 || ev.TargetId() != acc.Data.Me) return;
            lock (_lock)
            {
                if (!_p4BuffMoving) return;
            }

            var stid = ev.StatusId();
            var myIdx = acc.GetMyIndex();
            var changeComplete = (myIdx < 4 && stid == 2776) || (myIdx >= 4 && stid == 2775);
            if (!changeComplete) return;

            lock (_lock) _p4BuffMoving = false;
            StopMove(acc, "P4换Buff完成");
        }

        [ScriptMethod(name: "P4幻象冲初始", eventType: EventTypeEnum.RemoveCombatant, eventCondition: ["DataId:12607"], userControl: true)]
        public void P4_MirageStand(Event ev, ScriptAccessory acc)
        {
            if (_phase != DsrPhase.P4) return;
            lock (_lock)
            {
                if (_mirageStandHandled) return;
                _mirageStandHandled = true;
            }
            var myIdx = acc.GetMyIndex();
            var pos = myIdx >= 4 ? EyeCenter : MirageBase.RotatePoint(EyeCenter, myIdx * 90f.DegToRad());
            // 【独立延迟】P4MirageStandDelayMs
            DelayedMove(pos, P4MirageStandDelayMs, acc, "P4幻象冲初始");
        }

        [ScriptMethod(name: "P4幻象冲记录", eventType: EventTypeEnum.ActionEffect, eventCondition: ["ActionId:26820", "TargetIndex:1"], userControl: false)]
        public void P4_MirageRecord(Event ev, ScriptAccessory acc)
        {
            if (_phase != DsrPhase.P4) return;
            var tidx = acc.GetPlayerIdIndex(ev.TargetId());
            lock (_lock)
            {
                _p4MirageNum++;
                if (_p4MirageNum <= 2 && tidx >= 0 && tidx < 8) _p4MirageFirstTarget[tidx] = true;
                _p4MiragePos.Add((ev.TargetPosition().Position2Dirs(EyeCenter, 4, false) + 1) % 4);
                if (_p4MiragePos.Count == 2)
                {
                    _p4MiragePos.Sort();
                    _mirageEv.Set();
                }
            }
        }

        [ScriptMethod(name: "P4幻象冲等待回中记录", eventType: EventTypeEnum.ActionEffect, eventCondition: ["ActionId:26820", "TargetIndex:1"], userControl: false)]
        public void P4_MirageAwaitCenter(Event ev, ScriptAccessory acc)
        {
            if (_phase != DsrPhase.P4) return;
            if (ev.TargetId() != acc.Data.Me) return;
            lock (_lock)
            {
                if (_p4MirageNum > 6) return;
                _p4PrepareToCenter = true;
            }
        }

        [ScriptMethod(name: "P4幻象冲回中", eventType: EventTypeEnum.StatusAdd, eventCondition: ["StatusID:2776"], userControl: true)]
        public void P4_MirageCenter(Event ev, ScriptAccessory acc)
        {
            if (_phase != DsrPhase.P4) return;
            if (ev.TargetId() != acc.Data.Me) return;
            lock (_lock)
            {
                if (!_p4PrepareToCenter) return;
                if (_p4MirageNum > 6) return;
                _p4PrepareToCenter = false;
            }
            // 【独立延迟】P4MirageCenterDelayMs
            DelayedMove(EyeCenter, P4MirageCenterDelayMs, acc, "P4回中");
        }

        [ScriptMethod(name: "P4幻象冲交换", eventType: EventTypeEnum.ActionEffect, eventCondition: ["ActionId:26820", "TargetIndex:1"], userControl: true)]
        public void P4_MirageSwap(Event ev, ScriptAccessory acc)
        {
            if (_phase != DsrPhase.P4) return;
            lock (_lock)
            {
                if (_mirageSwapRunning) return;
                _mirageSwapRunning = true;
            }
            var gen = GetGen();
            var mirageEv = _mirageEv;
            _ = Task.Run(async () =>
            {
                try
                {
                    if (!mirageEv.Wait(EventWaitTimeoutMs))
                    {
                        // 超时后清掉半轮残留，避免下一轮 _p4MiragePos.Count 永远凑不到 2。
                        if (IsGen(gen) && _phase == DsrPhase.P4)
                        {
                            lock (_lock)
                            {
                                _p4MiragePos.Clear();
                                mirageEv.Reset();
                            }
                        }
                        return;
                    }
                    if (!IsGen(gen) || _phase != DsrPhase.P4) return;

                    int num;
                    List<int> pos;
                    int h, l;
                    lock (_lock)
                    {
                        num = _p4MirageNum;
                        pos = _p4MiragePos.ToList();
                        _p4MiragePos.Clear();
                        mirageEv.Reset();
                        h = num switch { 2 => 4, 4 => 6, 6 => _p4MirageFirstTarget.IndexOf(true), _ => 0 };
                        l = num switch { 2 => 5, 4 => 7, 6 => _p4MirageFirstTarget.LastIndexOf(true), _ => 0 };
                    }

                    if (num > 6 || pos.Count < 2) return;
                    var myIdx = acc.GetMyIndex();
                    Vector3? target = myIdx == h
                        ? MirageBase.RotatePoint(EyeCenter, pos[0] * 90f.DegToRad())
                        : (myIdx == l ? MirageBase.RotatePoint(EyeCenter, pos[1] * 90f.DegToRad()) : null);
                    if (!target.HasValue) return;

                    // 【独立延迟】P4MirageSwapDelayMs
                    DelayedMove(target.Value, P4MirageSwapDelayMs, acc, "P4幻象冲交换");
                }
                catch (Exception ex)
                {
                    Log(acc, $"P4幻象冲交换异常: {ex.Message}");
                }
                finally
                {
                    lock (_lock) _mirageSwapRunning = false;
                }
            });
        }

        #endregion

        #region P5 二运索尼

        [ScriptMethod(name: "P5 二运开始记录", eventType: EventTypeEnum.StartCasting,
            eventCondition: ["ActionId:27538"], userControl: false)]
        public void P5SecondRecord(Event ev, ScriptAccessory acc)
        {
            lock (_lock)
            {
                _p5Active = true;
                _p5sony = NewSonyList();
                Array.Clear(_p5Doom, 0, _p5Doom.Length);
                _p5IconByIndex.Clear();
                _p5GreekPos = Vector3.Zero;
            }
            BumpGen(acc, "P5二运开始");
        }

        [ScriptMethod(name: "P6 开场停止移动", eventType: EventTypeEnum.ActionEffect,
            eventCondition: ["ActionId:26215"], userControl: false)]
        public void P6Stop(Event ev, ScriptAccessory acc)
        {
            lock (_lock)
            {
                _p5Active = false;
                _fireBallCount = 0;
            }
            BumpGen(acc, "P6开场");
        }

        [ScriptMethod(name: "P5 二运盖里克位置记录", eventType: EventTypeEnum.SetObjPos,
            eventCondition: ["SourceDataId:12637"], userControl: false)]
        public void RecordGreekPos(Event ev, ScriptAccessory acc)
        {
            if (!IsP5Active()) return;
            if (!TryParsePosition(ev["SourcePosition"], out var pos)) return;
            lock (_lock)
            {
                _p5GreekPos = pos;
            }
        }

        [ScriptMethod(name: "P5 二运死宣记录", eventType: EventTypeEnum.StatusAdd,
            eventCondition: ["StatusID:2976"], userControl: false)]
        public void RecordDoom(Event ev, ScriptAccessory acc)
        {
            if (!IsP5Active()) return;
            var id = ev.TargetId();
            var index = acc.Data.PartyList.IndexOf(id);
            if (index < 0 || index >= 8) return;
            lock (_lock)
            {
                _p5Doom[index] = true;
                _p5sony[index] += 10;
            }
        }

        [ScriptMethod(name: "P5 二运索尼记录", eventType: EventTypeEnum.TargetIcon, userControl: false)]
        public void P5SonyRecord(Event ev, ScriptAccessory acc)
        {
            if (!TryParseHexId(ev["Id"], out var iconId)) return;

            // 全局记录图标基准（与 Karlin 原脚本的 firstTargetIcon 一致）。
            lock (_lock)
            {
                _firstTargetIcon ??= unchecked((int)iconId);
            }

            if (!IsP5Active()) return;
            var targetId = ev.TargetId();
            var index = acc.Data.PartyList.IndexOf(targetId);
            if (index < 0 || index >= 8) return;

            lock (_lock)
            {
                _p5IconByIndex[index] = iconId;
                var sony = unchecked((int)iconId) - _firstTargetIcon.Value + 49;
                if (sony >= 0 && sony <= 3)
                {
                    _p5sony[index] += sony;
                }
            }
        }

        [ScriptMethod(name: "P5 二运索尼自动移动", eventType: EventTypeEnum.TargetIcon, userControl: true)]
        public void P5SonyAutoMove(Event ev, ScriptAccessory acc)
        {
            if (!IsP5Active()) return;
            if (ev.TargetId() != acc.Data.Me) return;
            ScheduleP5Move(acc);
        }

        private void ScheduleP5Move(ScriptAccessory acc)
        {
            if (!EnableGreenMove) return;

            int gen, delay;
            lock (_lock)
            {
                if (!_p5Active || _p5MoveScheduled) return;
                _p5MoveScheduled = true;
                gen = _gen;
                delay = Math.Max(0, P5SonyDelayMs);
            }

            _ = Task.Run(async () =>
            {
                try
                {
                    // 原脚本延迟 100ms 等待同批 TargetIcon / 死宣记录完成，这里保持一致。
                    if (delay > 0) await Task.Delay(delay);

                    // 数据偶发未就绪时最多再等两次，避免直接移动到错误位置。
                    for (var attempt = 0; attempt < 3; attempt++)
                    {
                        if (!IsGen(gen) || !IsP5Active()) return;

                        if (TrySolveP5(acc, out var target, out var sony, out var priority, out var note))
                        {
                            var reason = $"P5二运索尼 sony={sony} priority={priority} target=({target.X:F2},{target.Y:F2},{target.Z:F2}) {note}";
                            Log(acc, reason);
                            MoveToPoint(target, acc, reason);
                            return;
                        }

                        Log(acc, $"P5二运索尼第 {attempt + 1} 次求解未就绪：{note}");
                        if (attempt < 2) await Task.Delay(250);
                    }

                    lock (_lock) _p5MoveScheduled = false;
                }
                catch (Exception ex)
                {
                    lock (_lock) _p5MoveScheduled = false;
                    WarnIpc(acc, ex);
                }
            });
        }

        private bool TrySolveP5(ScriptAccessory acc, out Vector3 target, out int sony, out bool priority, out string note)
        {
            target = Vector3.Zero;
            sony = 0;
            priority = false;
            note = string.Empty;

            var myIndex = acc.GetMyIndex();
            if (myIndex < 0 || myIndex >= 8)
            {
                note = "自己不在队伍列表";
                return false;
            }

            lock (_lock)
            {
                if (_p5GreekPos == Vector3.Zero)
                {
                    note = "尚未记录盖里克位置";
                    return false;
                }

                var sonyArray = _p5sony.ToArray();
                var mySony = sonyArray[myIndex];

                // 正常情况下走原版 firstTargetIcon 基准解析。
                // 如果脚本是在 P2 图标基准之后才加载/重载的，则退回到按本次索尼图标簇内最小编号解析。
                if (!IsHandledSony(mySony))
                {
                    if (TryResolveSonyFromIconCluster(sonyArray, myIndex, out var clusterSony, out var clusterArray))
                    {
                        mySony = clusterSony;
                        sonyArray = clusterArray;
                        note = "图标基准异常，已用图标簇回退解析；";
                    }
                    else
                    {
                        note = $"索尼值无法识别: {mySony}";
                        return false;
                    }
                }

                if (!IsHandledSony(mySony))
                {
                    note = $"索尼值无法处理: {mySony}";
                    return false;
                }

                sony = mySony;
                priority = Array.IndexOf(sonyArray, sony) == myIndex;

                var delta = new Vector3(_p5GreekPos.X - Center.X, _p5GreekPos.Y, _p5GreekPos.Z - Center.Z);
                if (delta.LengthSquared() < 0.0001f)
                {
                    note = "盖里克位置无效";
                    return false;
                }

                var npos = 4f * Vector3.Normalize(delta) + Center;

                float radian;
                switch (sony)
                {
                    // 死宣○
                    case 10: radian = priority ? -MathF.PI / 2f : MathF.PI / 2f; break;
                    // 死宣▽
                    case 11: radian = MathF.PI * 0.75f; break;
                    // 死宣□
                    case 12: radian = -MathF.PI * 0.75f; break;
                    // ▽
                    case 1: radian = -MathF.PI * 0.25f; break;
                    // □
                    case 2: radian = MathF.PI * 0.25f; break;
                    // ×
                    case 3: radian = priority ? 0f : MathF.PI; break;
                    default: note = $"未处理的索尼值: {sony}"; return false;
                }

                target = npos.RotatePoint(Center, radian);
                return true;
            }
        }

        /// <summary>
        /// 退回解析：P5 二运的索尼图标为 0x0119~0x011C 四个连续编号（外加每个副本固定的随机偏移）。
        /// 一组图标里编号最小的通常就是 ○，用簇内相对编号得到 0~3，再结合死宣记录得到 10~13。
        /// </summary>
        private bool TryResolveSonyFromIconCluster(int[] sonyArray, int myIndex, out int mySony, out int[] resolved)
        {
            mySony = 0;
            resolved = null;

            if (_p5IconByIndex.Count < 4 || !_p5IconByIndex.ContainsKey(myIndex)) return false;

            var min = uint.MaxValue;
            var max = 0u;
            foreach (var iconId in _p5IconByIndex.Values)
            {
                if (iconId < min) min = iconId;
                if (iconId > max) max = iconId;
            }
            if (max - min > 3) return false;

            var arr = new int[8];
            foreach (var pair in _p5IconByIndex)
            {
                var relative = (int)(pair.Value - min);
                if (relative < 0 || relative > 3) return false;
                arr[pair.Key] = relative + (_p5Doom[pair.Key] ? 10 : 0);
            }

            if (!IsHandledSony(arr[myIndex])) return false;
            mySony = arr[myIndex];
            resolved = arr;
            return true;
        }

        private static bool IsHandledSony(int sony)
        {
            return sony == 1 || sony == 2 || sony == 3 || sony == 10 || sony == 11 || sony == 12;
        }

        private static List<int> NewSonyList() => Enumerable.Repeat(0, 8).ToList();
        private bool IsP5Active() { lock (_lock) return _p5Active; }

        private static bool TryParseHexId(string s, out uint id)
        {
            id = 0;
            if (string.IsNullOrWhiteSpace(s)) return false;
            s = s.Replace("0x", "").Replace("0X", "").Trim();
            return uint.TryParse(s, NumberStyles.HexNumber, CultureInfo.InvariantCulture, out id);
        }

        private static bool TryParsePosition(string json, out Vector3 pos)
        {
            pos = Vector3.Zero;
            if (string.IsNullOrWhiteSpace(json)) return false;
            try
            {
                pos = JsonConvert.DeserializeObject<Vector3>(json);
                return true;
            }
            catch
            {
                return false;
            }
        }

        #endregion

        #region P6 火球范围改色

        [ScriptMethod(name: "P6 火球范围(改色)", eventType: EventTypeEnum.AddCombatant, eventCondition: ["DataId:13238"])]
        public void P6_FireBall(Event ev, ScriptAccessory acc)
        {
            lock (_lock)
            {
                _fireBallCount++;
                var dp = acc.Data.GetDefaultDrawProperties();

                // 第一波：中心十字火，使用自定义颜色
                if (_fireBallCount == 3)
                {
                    dp.Name = "P6 火球范围1";
                    dp.Scale = new(18, 44);
                    dp.Position = new Vector3(100, 0, 100);
                    dp.DestoryAt = 12000;
                    dp.Color = FirstCrossColor.V4;
                    acc.Method.SendDraw(DrawModeEnum.Default, DrawTypeEnum.Straight, dp);
                    dp.Rotation = float.Pi / 2;
                    acc.Method.SendDraw(DrawModeEnum.Default, DrawTypeEnum.Straight, dp);
                }

                // 第二波：保持原版
                if (_fireBallCount == 6)
                {
                    dp.Name = "P6 火球范围2";
                    dp.Scale = new(18, 70);
                    var ipos = JsonConvert.DeserializeObject<Vector3>(ev["SourcePosition"]);
                    var pos = new Vector3(100, 0, 100);
                    if (ipos.X < 93.5f) pos.X = 87;
                    if (ipos.X > 106.5f) pos.X = 113;
                    if (ipos.Z < 93.5f) pos.Z = 87;
                    if (ipos.Z > 106.5f) pos.Z = 113;
                    dp.Position = pos;
                    dp.Delay = 6000;
                    dp.DestoryAt = 12000 - dp.Delay;
                    dp.Color = acc.Data.DefaultDangerColor;
                    acc.Method.SendDraw(DrawModeEnum.Default, DrawTypeEnum.Straight, dp);
                    dp.Rotation = float.Pi / 2;
                    acc.Method.SendDraw(DrawModeEnum.Default, DrawTypeEnum.Straight, dp);
                }

                // 第三波：保持原版
                if (_fireBallCount == 9)
                {
                    dp.Name = "P6 火球范围3";
                    dp.Scale = new(18, 70);
                    var ipos = JsonConvert.DeserializeObject<Vector3>(ev["SourcePosition"]);
                    var pos = new Vector3(100, 0, 100);
                    if (ipos.X < 93.5f) pos.X = 87;
                    if (ipos.X > 106.5f) pos.X = 113;
                    if (ipos.Z < 93.5f) pos.Z = 87;
                    if (ipos.Z > 106.5f) pos.Z = 113;
                    dp.Position = pos;
                    dp.Delay = 8000;
                    dp.DestoryAt = 12000 - dp.Delay;
                    dp.Color = acc.Data.DefaultDangerColor;
                    acc.Method.SendDraw(DrawModeEnum.Default, DrawTypeEnum.Straight, dp);
                    dp.Rotation = float.Pi / 2;
                    acc.Method.SendDraw(DrawModeEnum.Default, DrawTypeEnum.Straight, dp);
                }
            }
        }

        #endregion

        #region P7

        [ScriptMethod(name: "P7Boss记录", eventType: EventTypeEnum.PlayActionTimeline, eventCondition: ["SourceDataId:12616"], userControl: false)]
        public void P7_BossRecord(Event ev, ScriptAccessory acc)
        {
            lock (_lock)
            {
                _bossId = ev.SourceId();
                _p5Active = false;
                _exaflare = new DsrExaflare(GetScoreList());
            }
            BumpGen(acc, "P7");
            ResetEv(ref _bladeEv);
        }

        [ScriptMethod(name: "P7阶段记录", eventType: EventTypeEnum.StartCasting, eventCondition: ["ActionId:regex:^(2805[179]|28206)$"], userControl: false)]
        public void P7_PhaseRecord(Event ev, ScriptAccessory acc)
        {
            lock (_lock)
            {
                _p5Active = false;
                _phase = _phase switch
                {
                    DsrPhase.P4 => DsrPhase.P7F1,
                    DsrPhase.P7F1 => DsrPhase.P7S1,
                    DsrPhase.P7S1 => DsrPhase.P7N1,
                    DsrPhase.P7N1 => DsrPhase.P7F2,
                    DsrPhase.P7F2 => DsrPhase.P7S2,
                    DsrPhase.P7S2 => DsrPhase.P7N2,
                    DsrPhase.P7N2 => DsrPhase.P7F3,
                    DsrPhase.P7F3 => DsrPhase.P7S3,
                    DsrPhase.P7S3 => DsrPhase.P7E,
                    _ => DsrPhase.P7F1
                };
            }
            BumpGen(acc, "P7阶段");
            if (_phase is DsrPhase.P7S1 or DsrPhase.P7S2 or DsrPhase.P7S3)
            {
                ResetEv(ref _bladeEv);
                lock (_lock) _exaflare = new DsrExaflare(GetScoreList());
            }
        }

        [ScriptMethod(name: "P7钢铁月环", eventType: EventTypeEnum.StatusAdd, eventCondition: ["StatusID:2056", "Param:regex:^(29[89])$"], userControl: false)]
        public void P7_Blade(Event ev, ScriptAccessory acc)
        {
            DsrExaflare ex;
            lock (_lock) ex = _exaflare;
            ex?.SetBladeType(ev.Param());
            if (_phase is DsrPhase.P7F1 or DsrPhase.P7F2 or DsrPhase.P7F3) _bladeEv.Set();
        }

        [ScriptMethod(name: "地火收集", eventType: EventTypeEnum.StartCasting, eventCondition: ["ActionId:28060"], userControl: false)]
        public void P7_Collect(Event ev, ScriptAccessory acc)
        {
            DsrExaflare ex;
            lock (_lock) ex = _exaflare;
            if (ex == null) return;
            var bossPos = GetBossPos(acc);
            var bossRot = GetBossRot(acc);
            lock (ex)
            {
                ex.SetBossPos(bossPos);
                ex.AddExaflare(ev.SourcePosition(), bossRot, ev.SourceRotation(), acc);
            }
        }

        [ScriptMethod(name: "地火自动移动", eventType: EventTypeEnum.StatusAdd, eventCondition: ["StatusID:2056", "Param:regex:^(29[89])$"], userControl: true)]
        public void P7_AutoMove(Event ev, ScriptAccessory acc)
        {
            DsrExaflare ex;
            lock (_lock) ex = _exaflare;
            if (ex == null || !(_phase is DsrPhase.P7F1 or DsrPhase.P7F2 or DsrPhase.P7F3) || !ex.ExaflareRecordComplete()) return;

            var gen = BumpGen(acc, "新地火");
            var bladeEv = _bladeEv;
            Task.Run(async () =>
            {
                try
                {
                    if (!bladeEv.Wait(EventWaitTimeoutMs)) return;
                    if (!IsGen(gen)) return;
                    List<Vector3> posList;
                    lock (ex) posList = ex.ExportExaflareSolution(acc, DebugLog);
                    if (posList == null) return;
                    for (var i = 0; i < posList.Count; i++)
                    {
                        // 原有机制节奏 + 每步独立附加延迟
                        var baseDelay = i == 0 ? 0 : (i == 2 ? IntervalMs : BaseMs + (i - 1) * IntervalMs);
                        var extraDelay = i switch { 0 => P7ExaflareStep0DelayMs, 1 => P7ExaflareStep1DelayMs, _ => P7ExaflareStep2DelayMs };
                        var totalDelay = Math.Max(0, baseDelay + extraDelay);
                        if (totalDelay > 0) { await Task.Delay(totalDelay); if (!IsGen(gen)) return; }
                        if (!IsGen(gen)) return;
                        MoveToPoint(posList[i], acc, $"地火{i}");
                    }
                }
                catch (Exception ex2)
                {
                    Log(acc, $"P7地火移动异常: {ex2.Message}");
                }
                finally { bladeEv.Reset(); }
            });
        }

        #endregion

        // ==================== 移动辅助 ====================
        /// <summary>
        /// 带独立延迟的移动。delayMs = 0 时等价于立即 MoveToPoint。
        /// 延迟期间若 _gen 变化（阶段切换/机制结束），自动取消移动。
        /// </summary>
        private void DelayedMove(Vector3 target, int delayMs, ScriptAccessory acc, string reason)
        {
            if (!EnableGreenMove) return;
            var ms = Math.Max(0, delayMs);
            if (ms == 0) { MoveToPoint(target, acc, reason); return; }
            var gen = GetGen();
            _ = Task.Run(async () =>
            {
                try
                {
                    await Task.Delay(ms);
                    if (!IsGen(gen)) { Log(acc, $"延迟移动取消({reason})：阶段已变化"); return; }
                    MoveToPoint(target, acc, reason);
                }
                catch (Exception ex)
                {
                    Log(acc, $"延迟移动异常({reason}): {ex.Message}");
                }
            });
        }

        private void MoveToPoint(Vector3 target, ScriptAccessory acc, string r)
        {
            if (!EnableGreenMove) return;
            try
            {
                CallIpc("ClearQueue", []);
                CallIpc("MoveToPoint", [target, GreenMoveTolerance > 0 ? GreenMoveTolerance : 0.1f, GreenMoveSpeedMultiplier > 0 ? GreenMoveSpeedMultiplier : 1f, true, 0, false]);
                Log(acc, $"移动 -> {r}");
            }
            catch (Exception ex) { WarnIpc(acc, ex); }
        }

        private void StopMove(ScriptAccessory acc, string r)
        {
            if (!EnableGreenMove) return;
            try
            {
                CallIpc("ClearQueue", []);
                CallIpc("Stop", []);
            }
            catch (Exception ex)
            {
                // 初始化/切换阶段时 PromeRotation 可能尚未就绪，这里只记日志，避免误报成移动失败。
                Log(acc, $"停止移动失败({r}): {ex.Message}");
            }
        }

        private void CallIpc(string method, object[] args)
        {
            var service = typeof(ScriptAccessory).Assembly.GetType("KodakkuAssist.Data.Service");
            var plugin = service?.GetProperty("PluginInterface", BindingFlags.Static | BindingFlags.Public | BindingFlags.NonPublic)?.GetValue(null) ?? throw new Exception("PluginInterface null");
            var generic = plugin.GetType().GetMethods().FirstOrDefault(m => m.Name == "GetIpcSubscriber" && m.IsGenericMethodDefinition && m.GetGenericArguments().Length == args.Length + 1) ?? throw new Exception("GetIpcSubscriber not found");
            var sub = generic.MakeGenericMethod(args.Select(a => a.GetType()).Append(typeof(object)).ToArray()).Invoke(plugin, ["PromeRotation.GreenMove." + method]);
            var inv = sub?.GetType().GetMethods().FirstOrDefault(m => m.Name == "InvokeAction") ?? throw new Exception($"{method} InvokeAction not found");
            try { inv.Invoke(sub, args); } catch (TargetInvocationException ex) when (ex.InnerException != null) { throw ex.InnerException; }
        }

        private void WarnIpc(ScriptAccessory acc, Exception ex)
        {
            lock (_lock)
            {
                if (_warnedIpc) return;
                _warnedIpc = true;
            }
            if (acc == null) return;
            try { acc.Method.SendChat("/e DSR自动移动：GreenMove IPC 调用失败，请确认 PromeRotation 已加载"); } catch { }
            try { acc.Log.Error($"[DSR_Move] IPC error: {ex}"); } catch { }
        }
    }

    public class DsrExaflare
    {
        private List<Vector3> PosList { get; set; } = Enumerable.Repeat(new Vector3(0, 0, 0), 3).ToList();
        private Vector3 BossPos { get; set; } = new Vector3(0, 0, 0);
        private List<int> DirList { get; set; } = [0, 0, 0];
        private uint BladeType { get; set; } = 0;
        public int RecordedNum = 0;
        private static readonly List<int> ScoreList = [2, 100, 50];

        public DsrExaflare(List<int> _) { }

        public void SetBossPos(Vector3 pos) => BossPos = pos;
        public void SetBladeType(uint type) => BladeType = type;
        public bool ExaflareRecordComplete() => RecordedNum == 3;

        public void AddExaflare(Vector3 pos, float bossRot, float exaRot, ScriptAccessory acc)
        {
            var idx = pos.FindRadian(BossPos).Minus(bossRot.Game2Logic()).Rad2Dirs(3, false);
            DirList[idx] = exaRot.Game2Logic().Minus(bossRot.Game2Logic()).Rad2Dirs(8);
            PosList[idx] = pos; RecordedNum++;
        }

        public List<Vector3> ExportExaflareSolution(ScriptAccessory acc, bool debug = true)
        {
            var one = BuildOneStep(acc);
            var two = BuildTwoStep(acc);
            var best = one.Score <= two.Score ? one : two;
            if (debug)
                acc?.Log.Debug($"[DSR_Move] P7地火选择 {(ReferenceEquals(best, one) ? "一步火" : "两步火")}：一步火={one.Score} 两步火={two.Score}");
            return best.PosList;
        }

        private ExaflareSolution BuildOneStep(ScriptAccessory acc)
        {
            var moveStep = 0; int idx;
            if (!IsFront(0)) idx = 0; else if (!IsFront(2)) idx = 2; else { idx = 0; moveStep++; }
            var pos2 = PosList[idx]; var pos3 = moveStep == 0 ? pos2 : PosList[1].PointInOutside(BossPos, 12f);
            var pos1 = FindPosAtFront(idx, acc.GetMyIndex() < 1); moveStep++;
            return new ExaflareSolution([pos1, pos2, pos3], moveStep, true, false, ScoreList);
        }

        private ExaflareSolution BuildTwoStep(ScriptAccessory acc)
        {
            var backPos = PosList[1]; var moveStep = 1; var pos1 = FindPos(1, true); var pos2 = backPos; Vector3 pos3;
            var p0 = IsBack(0); var p2 = IsBack(2);
            if (!p0 && !p2) pos3 = backPos; else if (!p0 && p2) { pos3 = backPos.RotatePoint(BossPos, 45f.DegToRad()); moveStep++; } else if (p0 && !p2) { pos3 = backPos.RotatePoint(BossPos, -45f.DegToRad()); moveStep++; } else { pos3 = PosList[1].PointInOutside(BossPos, 13.2f - 8f, true); moveStep++; }
            return new ExaflareSolution([pos1, pos2, pos3], moveStep, false, p0 && p2, ScoreList);
        }

        private Vector3 FindPos(int idx, bool cw) => BossPos.ExtendPoint(PosList[idx].FindRadian(BossPos) + (cw ? 50f.DegToRad() : -50f.DegToRad()), BladeType == 298 ? 8.5f : 7.5f);
        private Vector3 FindPosAtFront(int idx, bool tank) { if (tank) { if (idx == 0) return FindPos(idx, false); if (idx == 2) return FindPos(idx, true); } else { if (idx == 0) return FindPos(idx, true); if (idx == 2) return FindPos(idx, false); } return new Vector3(0, 0, 0); }
        private bool IsRight(int idx) => DirList[idx] % 2 == 0;
        private bool IsBack(int idx) => idx switch { 0 => !IsRight(idx) && DirList[idx] != 1, 2 => !IsRight(idx) && DirList[idx] != 7, _ => false };
        private bool IsFront(int idx) => idx switch { 0 => (IsRight(2) && DirList[2] != 6) || (!IsRight(1) && DirList[1] != 5), 2 => (IsRight(0) && DirList[0] != 2) || (!IsRight(1) && DirList[1] != 3), _ => false };

        public class ExaflareSolution(List<Vector3> pos, int step, bool front, bool uni, List<int> score)
        {
            public List<Vector3> PosList { get; set; } = pos;
            public int Score { get; set; } = 100 + score[0] * step + (front ? score[1] : 0) + (uni ? score[2] : 0);
        }
    }

    public static class Ext
    {
        public static int Position2Dirs(this Vector3 p, Vector3 c, int dirs, bool diag = true) => (int)(diag ? Math.Round(dirs / 2.0 - dirs / 2.0 * Math.Atan2(p.X - c.X, p.Z - c.Z) / Math.PI) % dirs : Math.Floor(dirs / 2.0 - dirs / 2.0 * Math.Atan2(p.X - c.X, p.Z - c.Z) / Math.PI) % dirs);
        public static Vector3 RotatePoint(this Vector3 p, Vector3 c, float rad) { Vector2 v = new(p.X - c.X, p.Z - c.Z); var r = MathF.PI - MathF.Atan2(v.X, v.Y) + rad; var len = v.Length(); return new(c.X + MathF.Sin(r) * len, c.Y, c.Z - MathF.Cos(r) * len); }
        public static Vector3 ExtendPoint(this Vector3 c, float rad, float len) => new(c.X + MathF.Sin(rad) * len, c.Y, c.Z - MathF.Cos(rad) * len);
        public static float FindRadian(this Vector3 p, Vector3 c) { var r = MathF.PI - MathF.Atan2(p.X - c.X, p.Z - c.Z); return r < 0 ? r + 2 * MathF.PI : r; }
        public static Vector3 FoldPointHorizon(this Vector3 p, float cx) => p with { X = 2 * cx - p.X };
        public static Vector3 FoldPointVertical(this Vector3 p, float cz) => p with { Z = 2 * cz - p.Z };
        public static Vector3 PointInOutside(this Vector3 p, Vector3 c, float len, bool isOut = false) { Vector2 v = new(p.X - c.X, p.Z - c.Z); return (p - c) / v.Length() * len * (isOut ? 1 : -1) + p; }
        public static float DegToRad(this float d) => (d + 360f) % 360f / 180f * float.Pi;
        public static float Game2Logic(this float r) => ((float.Pi - r) + float.Pi * 2) % (float.Pi * 2);
        public static float Minus(this float a, float b) => ((a - b) + float.Pi * 2) % (float.Pi * 2);
        public static int Rad2Dirs(this float r, int dirs, bool diag = true) { var res = diag ? Math.Round(r / (2f * float.Pi / dirs)) : Math.Floor(r / (2f * float.Pi / dirs)); return (int)((res + dirs) % dirs); }
        public static int GetMyIndex(this ScriptAccessory sa) => sa.Data.PartyList.IndexOf(sa.Data.Me);
        public static int GetPlayerIdIndex(this ScriptAccessory sa, ulong pid) => sa.Data.PartyList.IndexOf((uint)pid);
        public static uint SourceId(this Event e) => ParseHex(e["SourceId"]);
        public static uint TargetId(this Event e) => ParseHex(e["TargetId"]);
        public static uint StatusId(this Event e) => Newtonsoft.Json.JsonConvert.DeserializeObject<uint>(e["StatusID"]);
        public static uint Param(this Event e) => Newtonsoft.Json.JsonConvert.DeserializeObject<uint>(e["Param"]);
        public static Vector3 SourcePosition(this Event e) => Newtonsoft.Json.JsonConvert.DeserializeObject<Vector3>(e["SourcePosition"]);
        public static Vector3 TargetPosition(this Event e) => Newtonsoft.Json.JsonConvert.DeserializeObject<Vector3>(e["TargetPosition"]);
        public static float SourceRotation(this Event e) => Newtonsoft.Json.JsonConvert.DeserializeObject<float>(e["SourceRotation"]);
        private static uint ParseHex(string s) { if (string.IsNullOrEmpty(s)) return 0; try { return uint.Parse(s.Replace("0x", ""), System.Globalization.NumberStyles.HexNumber); } catch { return 0; } }
    }

}
