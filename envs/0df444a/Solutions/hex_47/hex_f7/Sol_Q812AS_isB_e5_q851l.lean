-- Prove2me | solution 1 for Q812AS.isB_e5_q851l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-17T14:57:40.593296+00:00
-- url     : https://prove2.me/submissions/06ac8aab-b362-45da-89b3-ddfa1da2da54

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_9a.hex_61.Def_ChachaPolyCt_StateInvTrim
import Definitions.hex_a2.hex_13.Def_Q851L000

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

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AS

open Q812L2
open Q812C (TR upd fsub32 fsub64)

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds
  Q772.ldVal Mem.readSized

theorem isB_e5_q851l_oai (X : MallocngState) (sc : Nat) (h7 : 7 ≤ sc) (h38 : sc ≤ 38) :
    (if (bOf X sc).toNat ≤ 99 then 0#64 else 1#64) = (if isBnc X sc then 1#64 else 0#64) ∧
    (if 99 < (bOf X sc).toNat then 0#64 else 1#64) = (if isBnc X sc then 0#64 else 1#64) := by
  have hib : isBnc X sc = decide (99 < (bOf X sc).toNat) := by
    unfold isBnc
    by_cases hh : 99 < (bOf X sc).toNat
    · rw [decide_eq_true ⟨h7, h38, hh⟩, decide_eq_true hh]
    · rw [decide_eq_false (fun h => hh h.2.2), decide_eq_false hh]
  rw [hib]
  by_cases hh : 99 < (bOf X sc).toNat
  · rw [decide_eq_true hh, if_neg (Nat.not_le.mpr hh), if_pos hh]; exact ⟨rfl, rfl⟩
  · rw [decide_eq_false hh, if_pos (Nat.le_of_not_lt hh), if_neg hh]; exact ⟨rfl, rfl⟩

end Q812AS
end

theorem solution : type_of% @Q812AS.isB_e5_q851l_oai := @Q812AS.isB_e5_q851l_oai
