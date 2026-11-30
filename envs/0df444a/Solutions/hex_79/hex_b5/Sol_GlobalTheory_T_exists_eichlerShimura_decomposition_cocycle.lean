-- Prove2me | solution 1 for GlobalTheory.T.exists_eichlerShimura_decomposition_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:14:33.589442+00:00
-- url     : https://prove2.me/submissions/8f3fcddc-f189-4b82-848a-e2890c5fdd22

import Mathlib
import Definitions.hex_98.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEichlerShimuraDecompositionCocycle
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_e5.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEichlerShimuraDecompositionCocycleStatement
import Theorems.hex_53.hex_e7.Thm_GlobalTheory_HeckeFamilyMatrices_EichlerShimura_exists_per_add_cj_per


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N M : ℕ) (Γ : Subgroup SL(2, ℤ)) (k : ℕ), 5 ≤ N → 0 < M → CongruenceSubgroup.Gamma M ≤ Γ → Γ ≤ CongruenceSubgroup.Gamma1 N → Odd k → 3 ≤ k → ∀ z ∈ Z1 Γ (k - 2), ∃ (f : ModularForm Γ (k : ℤ)) (h : CuspForm Γ (k : ℤ)), z - per Γ (k - 2) ⇑f - cj (per Γ (k - 2) ⇑h) ∈ B1 Γ (k - 2) := by
  first | exact @GlobalTheory.HeckeFamilyMatrices.EichlerShimura.exists_per_add_cj_per | exact GlobalTheory.HeckeFamilyMatrices.EichlerShimura.exists_per_add_cj_per | (intros; apply GlobalTheory.HeckeFamilyMatrices.EichlerShimura.exists_per_add_cj_per <;> assumption)
end _root_.GlobalTheory.T
