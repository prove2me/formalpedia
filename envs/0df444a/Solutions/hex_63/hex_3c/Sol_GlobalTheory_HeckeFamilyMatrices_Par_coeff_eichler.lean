-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.Par.coeff_eichler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:46:17.151384+00:00
-- url     : https://prove2.me/submissions/ccb98dba-9e61-4b69-88e1-d6468eadcd66

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_89.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEqStatement
import Definitions.hex_dc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariablesStatement
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspidalOfEichlerPeriodSubConjMemCoboundaries

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.Par
namespace GlobalTheory.HeckeFamilyMatrices.Par
theorem _root_.solution (w : ℕ) (f : ℍ → ℂ) (τ : ℍ) :
    (eichler w f τ).coeff w = ∫ t in (0 : ℝ)..1,
      (f ∘ ofComplex) (Complex.I + t * ((τ : ℂ) - Complex.I)) * ((τ : ℂ) - Complex.I) := by
  rw [eichler, finsetSum_coeff, Finset.sum_eq_single w]
  · rw [coeff_C_mul_X_pow]
    simp
  · intro b _ hbw
    rw [coeff_C_mul_X_pow, if_neg hbw.symm]
  · simp
end GlobalTheory.HeckeFamilyMatrices.Par
