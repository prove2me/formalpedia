-- Prove2me | solution 1 for GlobalTheory.T.exists_truncation_congr_of_padicContinuousEval_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:10:24.811118+00:00
-- url     : https://prove2.me/submissions/04ad5567-3169-4953-9a8a-d2502aa8832c

import Mathlib
import Definitions.hex_0a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTruncationCongrOfPadicContinuousEvalEqZero
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_de.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTruncationCongrOfPadicContinuousEvalEqZeroStatement
import Theorems.hex_c6.hex_69.Thm_GlobalTheory_trunc_dec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.QLog
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (O A : Type) [CommRing O] [CommRing A] [Algebra O A] (d : ℕ) (x : Fin d → A) (E : MvPowerSeries (Fin d) O →ₐ[O] A), IsEval p x E → ∀ (n N : ℕ) (f : MvPowerSeries (Fin d) O), E f = 0 → ∃ P : MvPolynomial (Fin d) O, (∀ α : Fin d →₀ ℕ, N ≤ α.degree → MvPolynomial.coeff α P = 0) ∧ (∀ α : Fin d →₀ ℕ, α.degree < N → MvPolynomial.coeff α P = MvPowerSeries.coeff α f) ∧ MvPolynomial.aeval x P ∈ Ideal.span (Set.range x) ^ N ⊔ Ideal.span {(p : A) ^ n} := by
  first | exact @GlobalTheory.trunc_dec | exact GlobalTheory.trunc_dec | (intros; apply GlobalTheory.trunc_dec <;> assumption)
end _root_.GlobalTheory.T
