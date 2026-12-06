-- Prove2me | solution 1 for GlobalTheory.T.polarization_functional_vanishes_on_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T23:25:09.795854+00:00
-- url     : https://prove2.me/submissions/b1db4d9a-d4f5-4e4c-9839-70dbc3a86004

import Mathlib
import Definitions.hex_30.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationFunctionalVanishesOnMonomial
import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_83.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationFunctionalVanishesOnMonomialStatement
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_Div_polar_prod_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.ArInt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : ℕ) (Ψ : MvPolynomial (Fin D) ℝ →ₗ[ℝ] ℝ) (j : Fin D), (∀ n : Fin D → ℤ, Ψ (lin (fun i => (n i : ℝ)) ^ D) = Ψ (lin (fun i => (Function.update n j 0 i : ℝ)) ^ D)) → Ψ (∏ k, MvPolynomial.X k) = 0 := by
  first | exact @GlobalTheory.Div.polar_prod_eq_zero | exact GlobalTheory.Div.polar_prod_eq_zero | (intros; apply GlobalTheory.Div.polar_prod_eq_zero <;> assumption)
end _root_.GlobalTheory.T
