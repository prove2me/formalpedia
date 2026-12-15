-- Prove2me | solution 1 for Q812AM3.fR_hi_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:34:12.514783+00:00
-- url     : https://prove2.me/submissions/2b0f91e5-bf8c-449f-8cd4-d3cbc9ab3be6

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_66.hex_73.Thm_Q812AM3_uhi_q837l

section
-- module Solutions.Q837L.Q812.AllocMetaV3_J
/-!
# q812 `__malloc_alloc_meta` (Brief R): word bookkeeping and the registers at the return

* slot and context words: their bytes, their writability, and when two of them are apart;
* `frameRd`: the frame read back through writes off `others`;
* `retRegs`: the callee-saved registers at the return.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML)

/-! ## Words -/

section
variable {env : HeapEnv} {p : MArgs} {s : Bool → State}

/-- The registers of the prologue above `x20`. -/
theorem fR_hi_q837l_oai (u : State) (B x0 : BitVec 64) :
    ∀ j : BitVec 5, 21 ≤ j.toNat → j ≠ 29#5 → j ≠ 30#5 → fR u B x0 j = u.regs.read j := by
  intro j h1 h2 h3
  unfold fR
  rw [uhi_q837l _ _ _ _ (by decide) h1, uhi_q837l _ _ _ _ (by decide) h1]
  unfold upd; rw [if_neg h2]

end

end Q812AM3
end

theorem solution : type_of% @Q812AM3.fR_hi_q837l_oai := @Q812AM3.fR_hi_q837l_oai
