-- Prove2me | solution 1 for GlobalTheory.LocalDivisor.ord_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:08:47.898464+00:00
-- url     : https://prove2.me/submissions/7c6cdaa7-446a-4d6f-b154-3d86d7f58783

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
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {x : E} (hx : x ≠ 0) (n : ℕ) :
    ord P (x ^ n) = n * ord P x := by
  induction n with
  | zero => simp [ord_one]
  | succ n ih => rw [pow_succ, ord_mul P (pow_ne_zero _ hx) hx, ih]; push_cast; ring
end GlobalTheory.LocalDivisor
