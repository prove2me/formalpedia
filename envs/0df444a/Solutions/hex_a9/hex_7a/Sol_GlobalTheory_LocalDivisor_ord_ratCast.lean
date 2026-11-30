-- Prove2me | solution 1 for GlobalTheory.LocalDivisor.ord_ratCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:55:06.764051+00:00
-- url     : https://prove2.me/submissions/7cfd9eb2-3c0b-4ad7-8560-3bfd5f7df65a

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeMapPrimeMap
import Definitions.hex_88.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdNonnegOfIsIntegral
import Theorems.hex_59.hex_1d.Thm_GlobalTheory_LocalDivisor_ord_natCast
import Theorems.hex_d1.hex_bf.Thm_GlobalTheory_LocalDivisor_ord_intCast
import Theorems.hex_80.hex_05.Thm_GlobalTheory_FixNormCls_ord_div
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
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hP : (ℓ : 𝓞 E) ∈ P.asIdeal) {q : ℚ} (hq : q ≠ 0) :
    ord P (q : E) = padicValRat ℓ q * ord P (ℓ : E) := by
  rw [Rat.cast_def, ord_div P (Int.cast_ne_zero.2 (Rat.num_ne_zero.2 hq))
    (Nat.cast_ne_zero.2 q.den_pos.ne'), ord_intCast P hℓ hP (Rat.num_ne_zero.2 hq),
    ord_natCast P hℓ hP q.den_pos.ne']
  simp only [padicValRat]
  ring
end GlobalTheory.LocalDivisor
