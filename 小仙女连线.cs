using System;
using System.Linq; 
using System.Numerics;
using KodakkuAssist.Script;
using KodakkuAssist.Module.GameEvent;
using KodakkuAssist.Module.Draw;

namespace FairyLineNamespace
{
    public enum VfxLineStyle
    {
        风格0_普通光线,
        风格1_宽大光带,
        风格2_细微激光,
        风格3_锁链连线,
        风格4_能量束,
        风格5_暗黑特效, 
        风格6,
        风格7,
        风格8,
        风格9,
    }

    [ScriptType(
        name: "小仙女连线",
        territorys: [], 
        guid: "a1b2c3d4-e5f6-7a8b-9c0d-1e2f3a4b5c6e", // 更新GUID防冲突
        version: "1.0.3.1",
        author: "Aiden")]
    public class FairyLineDrawer
    {
        [UserSetting("连线特效风格")]
        public VfxLineStyle LineStyle { get; set; } = VfxLineStyle.风格0_普通光线;

        [UserSetting("连线颜色 (部分特效可能不吃颜色)")]
        public ScriptColor LineColor { get; set; } = new() { V4 = new(0.2f, 1.0f, 0.2f, 1.0f) }; 

        [UserSetting("连线粗细倍率")]
        public float LineThickness { get; set; } = 1.0f; 

        public void Init(ScriptAccessory accessory)
        {
            accessory.Method.RegistFrameworkUpdateAction(() =>
            {
                DrawVfxLine(accessory);
            });
        }

        private void DrawVfxLine(ScriptAccessory accessory)
        {
            var fairy = accessory.Data.Objects.FirstOrDefault(x => x.DataId == 1008);
            if (fairy == null || fairy.IsDead) return;
            if (accessory.Data.MyObject == null) return;

            // 修复：强转为 uint，满足 API 的参数类型要求
            uint vfxIndex = (uint)LineStyle;

            accessory.Method.VfxMethod.CreateChanneling(
                vfxIndex, 
                accessory.Data.Me, 
                fairy.EntityId, 
                LineColor.V4, 
                100, 
                (ref Vector4 color, ref Vector4 pos, ref Vector3 scale) =>
                {
                    color = LineColor.V4;
                    scale = new Vector3(LineThickness); 
                }
            );
        }
    }
}