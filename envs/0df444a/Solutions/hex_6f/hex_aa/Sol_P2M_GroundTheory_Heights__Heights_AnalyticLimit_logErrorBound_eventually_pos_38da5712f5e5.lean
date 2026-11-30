-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_logErrorBound_eventually_pos_38da5712f5e5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:05:26.870844+00:00
-- url     : https://prove2.me/submissions/405a91e9-3dfd-4550-baf0-3e7fae5bc5c0

import Mathlib
import Definitions.hex_4d.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_C2ConvergenceHypothesesNonempty
import Definitions.hex_00.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPropertyF
import Theorems.hex_49.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ell_tendsto_atTop_8ba01e6e708d
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology Metric
open ReciprocityTheory.AnForm.A (regMax Mollifier)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData RegCharts errE errorWithLinear ell)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution (C : ℝ) (hC : 0 < C) :
    ∀ᶠ t in 𝓝[>] 0, 0 < t ∧ 0 < errorWithLinear C t ∧ C * t ≤ errorWithLinear C t := by
  filter_upwards [self_mem_nhdsWithin, ell_tendsto_atTop.eventually_gt_atTop 1] with t (ht : 0 < t) hl
  have hlog : 0 < Real.log (ell t) := Real.log_pos hl
  have h0 : 0 ≤ errE C t := div_nonneg (mul_nonneg hC.le hlog.le) (by linarith)
  have hCt : 0 < C * t := mul_pos hC ht
  refine ⟨ht, ?_, ?_⟩ <;> simp only [errorWithLinear] <;> linarith
end GroundTheory.Heights₂.Heights.AnalyticLimit
