-- Prove2me | solution 1 for Q812AS.x_cset_q851l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T14:55:54.677545+00:00
-- url     : https://prove2.me/submissions/28619247-fe85-4be3-b79b-9061520f7d63

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_9a.hex_61.Def_ChachaPolyCt_StateInvTrim

section
-- module Solutions.Q851L.Q851.AllocSlot_GA11
/-!
# q812 `alloc_slot` (Brief T): the mapped group's `is_bouncing` / `account_bounce`, `0x100c180`–`0x100c1f4`

`add x5, x22, #0x218` (`ctx`); `sub w3, w21, #7; cmp w3, #31; ldrb w1, [x5, #0x390]` (`seq`);
`b.hi` (class outside `7..38`: `mov w7, #1; mov w5, #0`); else `unmap_seq[sc-7]`, `bounces[sc-7]`,
`w5 = bounces > 99` (`is_bouncing`), `w7 = !w5`, and when `unmap_seq[sc-7] ≠ 0` and
`seq - unmap_seq[sc-7] ≤ 9` the store `bounces[sc-7] = bounces ≥ 99 ? 150 : bounces + 1`.
All paths meet at `0x100c200`: obligation `GrpMB`; `grpMap_of hB : GrpMap`.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Mem.readSized

theorem sw_01 (x : Bool) : BitVec.setWidth 64 (BitVec.setWidth 32 (if x = true then 0#64 else 1#64)) =
    (if x = true then 0#64 else 1#64) := by cases x <;> rfl

theorem x_cset_q851l_oai (u : State) (d : BitVec 5) (c : CondCode) (hd : (d == 31#5) = false) :
    execInstPure (.condSelect .W32 .CSINC (.gpr d) .xzr .xzr c) u =
      { u with regs := u.regs.write d (if ConditionHolds c u.pstate = true then 0#64 else 1#64), pc := u.pc + 4#64 } := by
  simp [execInstPure, execCondSelect, CpuState.readReg, CpuState.readReg32, CpuState.readReg64,
    CpuState.writeReg64, CpuState.writeReg, CpuState.advancePC, hd, sw_01]


end Q812AS
end

theorem solution : type_of% @Q812AS.x_cset_q851l_oai := @Q812AS.x_cset_q851l_oai
