-- Prove2me | solution 1 for GlobalTheory.SuperconnDiff.inv_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:19:32.895158+00:00
-- url     : https://prove2.me/submissions/0a3e27a5-8274-46eb-b13d-291a83772329

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_c2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormClosedOnCover
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Theorems.hex_eb.hex_1c.Thm_GlobalTheory_SuperconnDiff_det_at

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SuperconnDiff
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W]
namespace GlobalTheory.SuperconnDiff
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {A : Y → Matrix ι ι ℂ} {y : Y}
    (h : ∀ a b, ContDiffAt ℝ ∞ (fun q => A q a b) y) (h0 : (A y).det ≠ 0) (a b : ι) :
    ContDiffAt ℝ ∞ (fun q => (A q)⁻¹ a b) y := by
  have e : (fun q => (A q)⁻¹ a b) =
      fun q => ((A q).det)⁻¹ * ((A q).updateRow b (Pi.single a 1)).det := by
    funext q
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, Ring.inverse_eq_inv',
      smul_eq_mul]
  rw [e]
  refine ((det_at h).inv h0).mul (det_at fun i i' => ?_)
  by_cases hi : i = b
  · subst hi
    simpa using contDiffAt_const
  · simpa [Matrix.updateRow_ne hi] using h i i'
end GlobalTheory.SuperconnDiff
