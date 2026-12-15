-- Prove2me | solution 1 for Q812AM3.ctx_word_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:30:49.208262+00:00
-- url     : https://prove2.me/submissions/d38d22f1-b9e6-4e1c-ae42-b3dd4a3acd1c

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Theorems.hex_92.hex_e0.Thm_Q812Fr2_add_ofNat_add_q837l
import Theorems.hex_34.hex_e9.Thm_Q812Fr2_toNat_add_ofNat_q837l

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

/-- The context's words at offset `o` lie in the context. -/
theorem ctx_word_q837l_oai (o i : Nat) (h : o + i < 0x3a0) :
    InRange mallocCtxAddr 0x3a0 (mallocCtxAddr + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  simp only [InRange, mallocCtxAddr]
  rw [add_ofNat_add_q837l, toNat_add_ofNat_q837l _ _ (by
    have : (0x1011218#64 : BitVec 64).toNat = 0x1011218 := rfl; omega)]
  have : (0x1011218#64 : BitVec 64).toNat = 0x1011218 := rfl
  omega

end Q812AM3
end

theorem solution : type_of% @Q812AM3.ctx_word_q837l_oai := @Q812AM3.ctx_word_q837l_oai
