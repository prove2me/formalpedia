-- Prove2me | solution 1 for GlobalTheory.continuous_norm_mul_one_add_abs_log_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:37:39.855871+00:00
-- url     : https://prove2.me/submissions/df4b9948-32cc-4111-b445-7e3c0a6f3c84

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
import Definitions.hex_d4.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ContinuousNormMulOneAddAbsLogPow
import Theorems.hex_0d.hex_d7.Thm_GlobalTheory_HasLogGrowth_comp
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_HasLogGrowth_pow
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_IsLogBoundedScalar_comp
import Theorems.hex_fe.hex_80.Thm_GlobalTheory_IsLogBoundedScalar_pow
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_IsLogBounded_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open Filter Metric Function Asymptotics
open scoped Topology
namespace GlobalTheory
theorem _root_.solution (N : ℕ) :
    Continuous fun t : ℂ => ‖t‖ * (1 + |Real.log ‖t‖|) ^ (N + 1) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    have hn : Tendsto (fun t : ℂ => ‖t‖) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · exact (continuous_norm.tendsto' 0 0 norm_zero).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact norm_ne_zero_iff.mpr ht
    have hv : Tendsto (fun t : ℂ => 1 - Real.log ‖t‖) (𝓝[≠] 0) atTop := by
      have := tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsNE_zero.comp hn)
      exact (tendsto_atTop_add_const_left _ 1 this).congr fun t => by
        simp only [Function.comp_apply]; ring
    have hlim := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (N + 1)).comp hv).const_mul
      (Real.exp 1)
    rw [mul_zero] at hlim
    have hmain : Tendsto (fun t : ℂ => ‖t‖ * (1 + |Real.log ‖t‖|) ^ (N + 1)) (𝓝[≠] 0) (𝓝 0) := by
      refine hlim.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ) one_pos),
        self_mem_nhdsWithin] with t h1 h2
      have hpos : 0 < ‖t‖ := norm_pos_iff.mpr h2
      have hle : ‖t‖ ≤ 1 := by simpa using h1
      have hlog : Real.log ‖t‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hle
      simp only [Function.comp_apply]
      rw [abs_of_nonpos hlog, show -(1 - Real.log ‖t‖) = -1 + Real.log ‖t‖ by ring, Real.exp_add,
        Real.exp_log hpos]
      have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
      calc Real.exp 1 * ((1 - Real.log ‖t‖) ^ (N + 1) * (Real.exp (-1) * ‖t‖))
          = (Real.exp 1 * Real.exp (-1)) * (‖t‖ * (1 - Real.log ‖t‖) ^ (N + 1)) := by ring
        _ = ‖t‖ * (1 + -Real.log ‖t‖) ^ (N + 1) := by rw [he, one_mul, sub_eq_add_neg]
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
    convert hmain using 2
    simp
  · have hn : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
    exact continuous_norm.continuousAt.mul
      ((continuousAt_const.add ((Real.continuousAt_log hn).comp continuous_norm.continuousAt).abs).pow _)
end GlobalTheory
