-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Regular_ProjectiveLine_levi_ge_of_norm_le_6b09c2e43d0b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:53:52.836131+00:00
-- url     : https://prove2.me/submissions/18e2546c-50a8-46a3-ac40-3f5cf838a835

import Mathlib
import Definitions.hex_ef.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Statements
import Definitions.hex_0f.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyCharts
import Definitions.hex_80.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_ProjectiveLine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Regular
open MeasureTheory Metric Filter Topology Set
open scoped ContDiff
open GroundTheory.Heights₂.Heights (CP)
open ReciprocityTheory.AnForm.A (IsPsh polyMax Mollifier molli coordDiv limsupExt)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsCompatChart)
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
namespace GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
theorem _root_.solution {D : ℕ} (φ : (Fin D → ℂ) → ℝ) (y w : Fin D → ℂ) (M : ℝ)
    (h : ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ M) : -M * ‖w‖ ^ 2 ≤ levi φ y w := by
  set H := fderiv ℝ (fderiv ℝ φ) y with hH
  have hM : 0 ≤ M := (ContinuousLinearMap.opNorm_nonneg _).trans h
  have h1 : |H w w| ≤ M * ‖w‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖H w w‖ ≤ ‖H‖ * ‖w‖ * ‖w‖ := H.le_opNorm₂ w w
      _ ≤ M * ‖w‖ * ‖w‖ := by gcongr
      _ = M * ‖w‖ ^ 2 := by ring
  have hIw : ‖Complex.I • w‖ = ‖w‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h2 : |H (Complex.I • w) (Complex.I • w)| ≤ M * ‖w‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    calc ‖H (Complex.I • w) (Complex.I • w)‖ ≤ ‖H‖ * ‖Complex.I • w‖ * ‖Complex.I • w‖ :=
          H.le_opNorm₂ _ _
      _ ≤ M * ‖w‖ * ‖w‖ := by rw [hIw]; gcongr
      _ = M * ‖w‖ ^ 2 := by ring
  have e : levi φ y w = (H w w + H (Complex.I • w) (Complex.I • w)) / 4 := rfl
  rw [e]
  have := neg_abs_le (H w w)
  have := neg_abs_le (H (Complex.I • w) (Complex.I • w))
  have : 0 ≤ M * ‖w‖ ^ 2 := by positivity
  linarith
end GroundTheory.Heights₂.Heights.Regular.ProjectiveLine
