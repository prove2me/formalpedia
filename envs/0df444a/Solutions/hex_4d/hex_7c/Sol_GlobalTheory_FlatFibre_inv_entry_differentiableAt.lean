-- Prove2me | solution 1 for GlobalTheory.FlatFibre.inv_entry_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:18:47.103595+00:00
-- url     : https://prove2.me/submissions/7c045743-c064-4996-ba4e-2b2d76e0330b

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormVerticalNegativeImagPositive
import Theorems.hex_5d.hex_ca.Thm_GlobalTheory_FlatFibre_det_differentiableAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlatFibre
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.FlatFibre
theorem _root_.solution {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    {M : F → Matrix (Fin n) (Fin n) ℝ} {x : F}
    (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x) (hdet : (M x).det ≠ 0) (i j : Fin n) :
    DifferentiableAt ℝ (fun y => (M y)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine DifferentiableAt.mul ((det_differentiableAt hM).inv hdet) ?_
  refine det_differentiableAt fun k l => ?_
  by_cases hk : k = j
  · subst hk
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne hk]
    exact hM k l
end GlobalTheory.FlatFibre
