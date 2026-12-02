-- Prove2me | solution 1 for AesGcmDebianAll.Bs.list_ext16_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:15:23.1163+00:00
-- url     : https://prove2.me/submissions/b68f1bae-30d2-46bc-ace3-22a7f3279434

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathL
/-! # `layerL_pf`: un-bit-slice and the last round key -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem list_ext16_bs_oai (a b : List (BitVec 8)) (ha : a.length = 16) (hb : b.length = 16)
    (h : ∀ q, q < 16 → a.getD q 0 = b.getD q 0) : a = b := by
  apply List.ext_getElem (by rw [ha, hb])
  intro q h1 h2
  have := h q (by omega)
  simpa [List.getD_eq_getElem?_getD, h1, h2] using this

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.list_ext16_bs_oai := @AesGcmDebianAll.Bs.list_ext16_bs_oai
