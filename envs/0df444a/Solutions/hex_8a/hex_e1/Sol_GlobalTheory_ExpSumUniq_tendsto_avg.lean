-- Prove2me | solution 1 for GlobalTheory.ExpSumUniq.tendsto_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:56:20.057165+00:00
-- url     : https://prove2.me/submissions/edef4280-39d3-47a5-83ab-bb2e614c6e33

import Mathlib
import Definitions.hex_cc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing
import Theorems.hex_05.hex_5b.Thm_GlobalTheory_ExpSumUniq_avg_zero
import Theorems.hex_3c.hex_4c.Thm_GlobalTheory_ExpSumUniq_norm_avg_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.ExpSumUniq
namespace GlobalTheory.ExpSumUniq
theorem _root_.solution (m : ℝ) : Tendsto (fun R => avg R m) atTop (𝓝 (lim0 m)) := by
  by_cases hm : m = 0
  · subst hm
    simp only [lim0, if_true]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [avg_zero hR.ne']
  · simp only [lim0, hm, if_false]
    have h0 : Tendsto (fun R : ℝ => 1 / (Real.pi * |m|) * R⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul (1 / (Real.pi * |m|))
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_gt_atTop 0] with R hR
    exact norm_avg_le hR hm
end GlobalTheory.ExpSumUniq
