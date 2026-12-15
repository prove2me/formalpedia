-- Prove2me | solution 1 for Q812AM3.ctx_image_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:30:46.479606+00:00
-- url     : https://prove2.me/submissions/a33a4a32-ae0e-4daf-9332-d877f7020b6e

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2

section
-- module Solutions.Q837L.Q812.Frame2
open ChachaPolyCt Arm64 Mng

set_option linter.unusedVariables false

namespace Q812Fr2

/-! ## Generic list and arithmetic facts -/

/-! ## Geometry of groups -/


/-! ## User blocks -/


/-! ## Memory transfer -/

/-! ## Groups in memory -/


/-! ## The context and `meta` areas -/

/-! ## The `auxv` clauses -/


/-! ## Static bytes -/

theorem heapStatic_image {a : BitVec 64} (h : HeapStatic a) : InImage a := by
  simp only [HeapStatic, InImage, InRange, mallocCtxAddr, mallocLockAddr, mallocReplacedAddr] at *
  bv_omega

end Q812Fr2
end

section
-- module Solutions.Q837L.Q812.AllocMetaV3_C
/-!
# q812 `__malloc_alloc_meta` (Brief R): what the call keeps

The bytes `__malloc_alloc_meta` changes (`W`) lie off the groups' mappings and live blocks, in the
image only in `__malloc_context`'s first `0x50` bytes and its `brk` word, and off every group's
`meta`. Then the groups, the live blocks, `MAnon`, the `libc` words and the rest of the context
carry over (`keepParts`), and `CtxRep` follows from its mutable words (`ctxRep_mod`).
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

theorem ctx_image_q837l_oai {a : BitVec 64} (h : InRange mallocCtxAddr 0x3a0 a) : InImage a :=
  heapStatic_image (Or.inl h)

end Q812AM3
end

theorem solution : type_of% @Q812AM3.ctx_image_q837l_oai := @Q812AM3.ctx_image_q837l_oai
