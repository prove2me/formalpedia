-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.cj_mem_Z1_cj_mem_B1_per_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:33:33.949511+00:00
-- url     : https://prove2.me/submissions/8d87b3a0-d2a9-4395-ba33-57f191eb6d4e

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_bd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerShimuraConjCocyclesCoboundariesPeriodSmul
import Theorems.hex_0c.hex_b6.Thm_GlobalTheory_HeckeFamilyMatrices_polynomialMapCoeffConj_mem_eichlerShimuraCocycles
import Theorems.hex_b2.hex_5d.Thm_GlobalTheory_HeckeFamilyMatrices_polynomialMapCoeffConj_mem_eichlerShimuraCoboundaries
import Theorems.hex_c4.hex_a8.Thm_GlobalTheory_HeckeFamilyMatrices_per_smul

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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices
namespace GlobalTheory.HeckeFamilyMatrices
theorem _root_.solution : ∀ (Γ : Subgroup SL(2, ℤ)) (w : ℕ), (∀ z ∈ Z1 Γ w, cj z ∈ Z1 Γ w) ∧
    (∀ z ∈ B1 Γ w, cj z ∈ B1 Γ w) ∧ ∀ (f : ℍ → ℂ) (c : ℂ), per Γ w (c • f) = c • per Γ w f :=
  fun Γ w => ⟨polynomialMapCoeffConj_mem_eichlerShimuraCocycles Γ w, polynomialMapCoeffConj_mem_eichlerShimuraCoboundaries Γ w, per_smul Γ w⟩
end GlobalTheory.HeckeFamilyMatrices
