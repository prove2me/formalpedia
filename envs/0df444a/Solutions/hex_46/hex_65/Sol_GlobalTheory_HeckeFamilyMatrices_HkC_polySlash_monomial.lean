-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.HkC.polySlash_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:22:34.422743+00:00
-- url     : https://prove2.me/submissions/1b083edc-bb9a-4db3-930d-1598ee77ee80

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
import Theorems.hex_d8.hex_ea.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_apply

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
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HkC
namespace GlobalTheory.HeckeFamilyMatrices.HkC
theorem _root_.solution (w : ℕ) (g : Matrix (Fin 2) (Fin 2) ℤ) (k : ℕ) (c : ℂ) (hk : k ≤ w) :
    slP w g (monomial k c) = C c * (lA g ^ k * lB g ^ (w - k)) := by
  rw [polySlash_apply, Finset.sum_eq_single k]
  · simp
  · intro i _ hik; simp [coeff_monomial, Ne.symm hik]
  · intro h; simp at h; omega
end GlobalTheory.HeckeFamilyMatrices.HkC
