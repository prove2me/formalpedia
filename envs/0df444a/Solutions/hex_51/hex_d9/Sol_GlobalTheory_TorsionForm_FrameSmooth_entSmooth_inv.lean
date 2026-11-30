-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FrameSmooth.entSmooth_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:45:25.489653+00:00
-- url     : https://prove2.me/submissions/5731ebaf-70f1-435e-a88e-3482c8d5144a

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAt
import Theorems.hex_50.hex_71.Thm_GlobalTheory_TorsionForm_FrameSmooth_entSmooth_det
import Theorems.hex_c1.hex_a3.Thm_GlobalTheory_TorsionForm_FrameSmooth_entSmooth_updateRow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FrameSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E}
namespace GlobalTheory.TorsionForm.FrameSmooth
theorem _root_.solution {m : ℕ} {f : E → Matrix (Fin m) (Fin m) ℂ} (hf : EntSmooth f B)
    (hu : ∀ b ∈ B, IsUnit (f b)) : EntSmooth (fun b => (f b)⁻¹) B := by
  intro i j
  have hd : ∀ b ∈ B, (f b).det ≠ 0 := fun b hb =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (hu b hb)).ne_zero
  have e : (fun b => (f b)⁻¹ i j) = fun b => ((f b).det)⁻¹ * (f b).adjugate i j := by
    funext b; simp [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  refine ((entSmooth_det hf).inv hd).mul ?_
  simp only [Matrix.adjugate_apply]
  exact entSmooth_det (entSmooth_updateRow hf _ _)
end GlobalTheory.TorsionForm.FrameSmooth
