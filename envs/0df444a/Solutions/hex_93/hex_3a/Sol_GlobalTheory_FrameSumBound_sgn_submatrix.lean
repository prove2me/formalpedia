-- Prove2me | solution 1 for GlobalTheory.FrameSumBound.sgn_submatrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:18:02.984158+00:00
-- url     : https://prove2.me/submissions/38deca1a-94b9-4226-82f7-bcd057b647fd

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_43.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SumBoundStatementPfC
import Definitions.hex_6b.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfS
import Definitions.hex_c3.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpCStatementPfA
import Definitions.hex_91.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IsUpqSubmatrix
import Theorems.hex_35.hex_14.Thm_GlobalTheory_FrameSumBound_swapIdx_inr
import Theorems.hex_e9.hex_60.Thm_GlobalTheory_FrameSumBound_swapIdx_inl_val
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.FrameSumBound
namespace GlobalTheory.FrameSumBound
theorem _root_.solution {r p : ℕ} (hp : p ≤ r) :
    (Matrix.diagonal fun a : Fin r => ((sgn p (a : ℕ) : ℝ) : ℂ)).submatrix (swapIdx hp) (swapIdx hp) =
      -Jf (r - p) p := by
  rw [Matrix.submatrix_diagonal_equiv]
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · by_cases h : i = j
    · subst h; simp [Jf, swapIdx_inl_val, sgn]
    · simp [Jf, h, Matrix.one_apply_ne h]
  · simp [Jf]
  · simp [Jf]
  · by_cases h : i = j
    · subst h; simp [Jf, swapIdx_inr, sgn]
    · simp [Jf, h, Matrix.one_apply_ne h]
end GlobalTheory.FrameSumBound
