-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.HkC.rep_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:35:40.118818+00:00
-- url     : https://prove2.me/submissions/1fbaa4df-d2a0-4f46-8cbb-a04b6bba8e16

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
import Theorems.hex_20.hex_fc.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_matm
import Theorems.hex_66.hex_eb.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_det_rep
import Theorems.hex_23.hex_8b.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_cancel_right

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
theorem _root_.solution (hD : IsDCReps Γ α δ) (hα : α.det ≠ 0) {a b : Γ} {j k : ι}
    (h : mat a * δ j = mat b * δ k) : j = k ∧ a = b := by
  obtain ⟨γ1, γ2, hj⟩ := hD.1 j
  obtain ⟨i, _, hi⟩ := hD.2 (a * γ1) γ2
  have e1 : mat ↑(a * γ1) * α * mat γ2 = mat a * δ j := by rw [hj, matm]; simp only [mul_assoc]
  have hjk : j = k := (hi j ⟨a, e1⟩).trans (hi k ⟨b, e1.trans h⟩).symm
  subst hjk
  refine ⟨rfl, ?_⟩
  have := cancel_right (by rw [det_rep hD]; exact hα) h
  exact Subtype.ext (Subtype.ext this)
end GlobalTheory.HeckeFamilyMatrices.HkC
