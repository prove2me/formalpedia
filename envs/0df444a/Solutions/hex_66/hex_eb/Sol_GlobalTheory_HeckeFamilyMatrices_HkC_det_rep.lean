-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.HkC.det_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:23:27.609459+00:00
-- url     : https://prove2.me/submissions/2f070e63-b02a-4705-943b-31f1fa82da7e

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
import Theorems.hex_a5.hex_f2.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_det_mat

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
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HkC
variable {Γ : Subgroup SL(2, ℤ)} {α : Matrix (Fin 2) (Fin 2) ℤ} {ι : Type} {δ : ι → Matrix (Fin 2) (Fin 2) ℤ}
namespace GlobalTheory.HeckeFamilyMatrices.HkC
theorem _root_.solution (hD : IsDCReps Γ α δ) (i : ι) : (δ i).det = α.det := by
  obtain ⟨γ1, γ2, h⟩ := hD.1 i
  rw [h, Matrix.det_mul, Matrix.det_mul, det_mat, det_mat]; ring
end GlobalTheory.HeckeFamilyMatrices.HkC
