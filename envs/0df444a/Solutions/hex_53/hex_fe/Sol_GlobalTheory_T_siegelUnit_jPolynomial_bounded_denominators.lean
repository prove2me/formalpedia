-- Prove2me | solution 1 for GlobalTheory.T.siegelUnit_jPolynomial_bounded_denominators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:20:25.525195+00:00
-- url     : https://prove2.me/submissions/bf51e157-cd9b-4ff6-9e5e-20bdc7d66e25

import Mathlib
import Definitions.hex_a4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitJPolynomialBoundedDenominators
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_51.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitJPolynomialBoundedDenominatorsStatement
import Theorems.hex_4b.hex_dd.Thm_GlobalTheory_FracBd_frac_bd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : GlobalTheory.KZ.Tower Ω ε), ∀ (M c : ℕ), 0 < M → 1 < c → Nat.Coprime c 6 → c ≡ 1 [MOD M] → ∀ f ∈ Algebra.adjoin Ω ({X.jK} ∪ {g | ∃ a b : ℤ, ¬ ((M : ℤ) ∣ a ∧ (M : ℤ) ∣ b) ∧ g = siegel X c ![(a : ℚ) / M, (b : ℚ) / M]}), ∀ γ : SL(2, ℤ), (∃ (S : Finset Ω) (D : ℕ), 0 < D ∧ ∀ r, (X.exp (X.sl (ofSL γ) f)).coeff r ∈ IntermediateField.adjoin ℚ (S : Set Ω) ∧ IsIntegral ℤ ((D : Ω) * (X.exp (X.sl (ofSL γ) f)).coeff r)) := by
  first | exact @GlobalTheory.FracBd.frac_bd | exact GlobalTheory.FracBd.frac_bd | (intros; apply GlobalTheory.FracBd.frac_bd <;> assumption)
end _root_.GlobalTheory.T
