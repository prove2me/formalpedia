-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_logErrorBound_tendsto_zero_e3206a9cc839
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:32:34.14664+00:00
-- url     : https://prove2.me/submissions/8bd730ea-5f19-4d9c-a281-6c6afefe5e5d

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
theorem _root_.solution (C : ℝ) : Tendsto (errorWithLinear C) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t => Real.log (ell t) ^ 1 / (1 * ell t + 0)) (𝓝[>] 0) (𝓝 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp ell_tendsto_atTop
  have h2 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (h1.const_mul C).add (h2.const_mul C)
  simp only [mul_zero, add_zero, pow_one, one_mul] at h
  refine h.congr fun t => ?_
  simp only [errorWithLinear, errE]
  ring
end GroundTheory.Heights₂.Heights.AnalyticLimit
