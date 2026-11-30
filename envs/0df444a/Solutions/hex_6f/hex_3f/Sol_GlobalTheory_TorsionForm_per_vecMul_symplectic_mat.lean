-- Prove2me | solution 1 for GlobalTheory.TorsionForm.per_vecMul_symplectic_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:23:54.938947+00:00
-- url     : https://prove2.me/submissions/75c8f425-a0d6-47e5-b137-41f1566b6303

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_68.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodVectorMoebiusTransform

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm
namespace GlobalTheory.TorsionForm
theorem _root_.solution {g : ℕ} (γ : Sp g) (T : Matrix (Fin g) (Fin g) ℂ) (y : Fl g) :
    per T (y ᵥ* γ.mat) =
      (fun i => (y (Sum.inl i) : ℂ)) ᵥ*
        (γ.mat.toBlocks₁₁.map (fun t : ℝ => (t : ℂ)) * T +
          γ.mat.toBlocks₁₂.map (fun t : ℝ => (t : ℂ))) +
      (fun i => (y (Sum.inr i) : ℂ)) ᵥ* den γ T := by
  have hp : (fun i => (((y ᵥ* γ.mat) (Sum.inl i) : ℝ) : ℂ)) =
      (fun i => (y (Sum.inl i) : ℂ)) ᵥ* γ.mat.toBlocks₁₁.map (fun t : ℝ => (t : ℂ)) +
      (fun i => (y (Sum.inr i) : ℂ)) ᵥ* γ.mat.toBlocks₂₁.map (fun t : ℝ => (t : ℂ)) := by
    funext i
    simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₁₁, Matrix.toBlocks₂₁]
  have hq : (fun i => (((y ᵥ* γ.mat) (Sum.inr i) : ℝ) : ℂ)) =
      (fun i => (y (Sum.inl i) : ℂ)) ᵥ* γ.mat.toBlocks₁₂.map (fun t : ℝ => (t : ℂ)) +
      (fun i => (y (Sum.inr i) : ℂ)) ᵥ* γ.mat.toBlocks₂₂.map (fun t : ℝ => (t : ℂ)) := by
    funext i
    simp [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.toBlocks₁₂, Matrix.toBlocks₂₂]
  unfold per den
  rw [hp, hq, Matrix.add_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.vecMul_add,
    Matrix.vecMul_add]
  abel
end GlobalTheory.TorsionForm
