-- Prove2me | solution 1 for GlobalTheory.FrameSumBound.isUpq_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:26:33.528912+00:00
-- url     : https://prove2.me/submissions/85ddbb15-bc40-4d5c-bc8b-b42b63a632c5

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_43.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SumBoundStatementPfC
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsUpqSubmatrix
import Theorems.hex_f0.hex_17.Thm_GlobalTheory_FrameSumBound_isUpq_submatrix
import Theorems.hex_e4.hex_12.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExF_det_ne_of_orth
import Theorems.hex_9b.hex_98.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_gram_mul
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.FrameSumBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.FrameSumBound
theorem _root_.solution {r : ℕ} (X : Data E r) {x0 y : Frame X.Ψ r} (h0 : IsOrth X x0)
    (hy : IsOrth X y) (τ : X.Ψ) :
    IsUpq (((mat x0 τ)⁻¹ * mat y τ).submatrix (swapIdx X.p0_le) (swapIdx X.p0_le)) := by
  apply isUpq_submatrix
  have hu : IsUnit (mat x0 τ).det := isUnit_iff_ne_zero.mpr (ExF.det_ne_of_orth X h0 τ)
  have h := hy τ
  conv_lhs at h => rw [← Matrix.mul_nonsing_inv_cancel_left (mat x0 τ) (mat y τ) hu]
  rw [FrameDegreeData.gram_mul, h0 τ] at h
  exact h
end GlobalTheory.FrameSumBound
