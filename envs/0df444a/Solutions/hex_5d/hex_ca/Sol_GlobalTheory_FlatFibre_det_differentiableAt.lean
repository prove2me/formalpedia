-- Prove2me | solution 1 for GlobalTheory.FlatFibre.det_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:06:39.368049+00:00
-- url     : https://prove2.me/submissions/87453e78-bd3f-4e54-bfc4-f5db811d190f

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_1f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormVerticalNegativeImagPositive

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
    (hM : ∀ i j, DifferentiableAt ℝ (fun y => M y i j) x) :
    DifferentiableAt ℝ (fun y => (M y).det) x := by
  simp only [Matrix.det_apply']
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine DifferentiableAt.const_mul ?_ _
  have h' : ∀ i, DifferentiableAt ℝ (fun y => M y (σ i) i) x := fun i => hM _ _
  first
  | fun_prop
  | exact DifferentiableAt.finset_prod (fun i _ => h' i)
end GlobalTheory.FlatFibre
