-- Prove2me | solution 1 for GlobalTheory.LocalDivisor.ord_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:09:56.388383+00:00
-- url     : https://prove2.me/submissions/5c4b465d-8fa6-481b-931b-81eb1ac8f8cb

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
import Theorems.hex_6e.hex_4a.Thm_GlobalTheory_FixNormCls_ord_mul
import Theorems.hex_2f.hex_bb.Thm_GlobalTheory_FixNormCls_ord_one
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk



set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.FixNormCls
open scoped Classical nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.LocalDivisor
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LocalDivisor
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (x : E) : ord P (-x) = ord P x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h1 : ord P (-1 : E) = 0 := by
    have := ord_mul P (x := (-1 : E)) (y := -1) (by norm_num) (by norm_num)
    rw [show (-1 : E) * -1 = 1 by ring, ord_one] at this
    linarith
  rw [show -x = (-1 : E) * x by ring, ord_mul P (by norm_num) hx, h1, zero_add]
end GlobalTheory.LocalDivisor
