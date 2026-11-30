-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.PerCoc.per_mem_Z1_and_eq_slP_eichler_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:16:28.595145+00:00
-- url     : https://prove2.me/submissions/627463fc-db76-41b9-a256-008c385802f7

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_dc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariablesStatement
import Definitions.hex_1d.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEq
import Theorems.hex_ab.hex_5c.Thm_GlobalTheory_HeckeFamilyMatrices_PerCoc_polySlash_polySlash
import Theorems.hex_57.hex_34.Thm_GlobalTheory_HeckeFamilyMatrices_PerCoc_polySlash_mem_degreeLT
import Theorems.hex_7b.hex_d4.Thm_GlobalTheory_HeckeFamilyMatrices_PerCoc_per_eq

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
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.PerCoc
namespace GlobalTheory.HeckeFamilyMatrices.PerCoc
theorem _root_.solution : ∀ (Γ : Subgroup SL(2, ℤ)) (k : ℕ), 2 ≤ k → ∀ f : ModularForm Γ (k : ℤ),
    per Γ (k - 2) ⇑f ∈ Z1 Γ (k - 2) ∧ ∀ (γ : Γ) (τ : ℍ), per Γ (k - 2) ⇑f γ =
      slP (k - 2) (mat γ) (eichler (k - 2) ⇑f ((γ : SL(2, ℤ)) • τ)) - eichler (k - 2) ⇑f τ := by
  intro Γ k hk f
  refine ⟨⟨fun γ => polySlash_mem_degreeLT _ _ _, fun γ δ => ?_⟩, per_eq Γ k hk f⟩
  rw [per_eq Γ k hk f γ ((δ : SL(2, ℤ)) • UpperHalfPlane.I), map_sub, polySlash_polySlash]
  simp only [per, mat, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, mul_smul]
  ring
end GlobalTheory.HeckeFamilyMatrices.PerCoc
