-- Prove2me | solution 1 for Q812AM3.ctxF_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:33:02.004236+00:00
-- url     : https://prove2.me/submissions/8873b7ea-023b-4240-ae60-53521e6350e5

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000
import Theorems.hex_7d.hex_5b.Thm_Q812AM3_ctx_image_q837l
import Theorems.hex_9b.hex_6e.Thm_Q812AM3_ctx_word_q837l
import Theorems.hex_e2.hex_96.Thm_Q812AM3_keepF64i_q837l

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

/-- A context word kept by the frame. -/
theorem ctxF_q837l_oai (c : AC env p s) (b : Bool) {c0 : Nat} (hc : c0 + 8 ≤ 0x3a0) {v : BitVec 64}
    (h : U64At (s b).mem (mallocCtxAddr + BitVec.ofNat 64 c0) v) :
    U64At (fM (s b) (fB (s false).sp)) (mallocCtxAddr + BitVec.ofNat 64 c0) v :=
  keepF64i_q837l c b (fun i hi => ctx_image_q837l (ctx_word_q837l c0 i (by omega))) h

end

end Q812AM3
end

theorem solution : type_of% @Q812AM3.ctxF_q837l_oai := @Q812AM3.ctxF_q837l_oai
