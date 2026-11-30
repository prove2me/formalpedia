-- Prove2me | solution 1 for GlobalTheory.ReframeSmooth.contDiffOn_inv_cplx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:46:17.398956+00:00
-- url     : https://prove2.me/submissions/61a00223-c305-426d-98fd-336b47bcc7f9

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_8f.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnReframe
import Theorems.hex_df.hex_81.Thm_GlobalTheory_ReframeSmooth_contDiffOn_det_cplx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ReframeSmooth
namespace GlobalTheory.ReframeSmooth
theorem _root_.solution {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}
    {M : X → Matrix (Fin n) (Fin n) ℂ} {s : Set X}
    (h : ∀ a b, ContDiffOn ℝ ∞ (fun v => M v a b) s) (hd : ∀ v ∈ s, (M v).det ≠ 0) (a b : Fin n) :
    ContDiffOn ℝ ∞ (fun v => (M v)⁻¹ a b) s := by
  have e : ∀ v, (M v)⁻¹ a b = ((M v).det)⁻¹ * (M v).adjugate a b := fun v => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rfl
  simp only [e, Matrix.adjugate_apply]
  refine ContDiffOn.mul ((contDiffOn_det_cplx h).inv hd) (contDiffOn_det_cplx fun c d => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiffOn_const
  · exact h _ _
end GlobalTheory.ReframeSmooth
