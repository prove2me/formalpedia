-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.causalWeightedBV_continuousAt_zeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:38:20.346595+00:00
-- url     : https://prove2.me/submissions/449736de-2641-4c30-8a36-3f4c703f47a5

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Definitions.hex_f7.hex_37.Def_Kyprianou_Ch08_CausalSmoothnessOperators_v1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

theorem solution
    (H : ℝ → ℝ) (hH : Integrable H volume)
    (hz : ∀ x ≤ 0, H x = 0)
    (hBV : BoundedVariationOn (fun x : ℝ => x * H x) univ) :
    ContinuousAt (fun x : ℝ => x * H x) 0 := by
  let F : ℝ → ℝ := fun x => x*H x
  obtain ⟨l, hl⟩ := hBV.exists_tendsto_right (0 : ℝ)
  have hlim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 l) := by
    simpa only [univ_inter] using hl
  have hl0 : l = 0 := by
    by_contra hh
    let c : ℝ := ‖l‖ / 2
    have hc : 0 < c := half_pos (norm_pos_iff.mpr hh)
    have hsmall : ∀ᶠ x in 𝓝[>] (0 : ℝ), c < ‖F x‖ :=
      hlim.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hh)))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hsmall
    obtain ⟨δ, hδ, hcmp⟩ := hsmall
    have hN : IntegrableOn (fun x : ℝ => x⁻¹) (Ioo (0 : ℝ) δ) volume := by
      apply ((hH.norm.div_const c).integrableOn (s := Ioo (0 : ℝ) δ)).mono'
        measurable_inv.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
      have hd : dist x 0 < δ := by
        simpa only [Real.dist_eq, sub_zero, abs_of_pos hx.1] using hx.2
      have h := hcmp hd hx.1
      change c < ‖x * H x‖ at h
      rw [norm_mul, Real.norm_of_nonneg hx.1.le] at h
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hx.1.le), le_div_iff₀ hc,
        inv_mul_eq_div, div_le_iff₀ hx.1]
      simpa only [mul_comm] using h.le
    have hbad : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Ioo (0 : ℝ) δ) volume := by
      simpa only [Real.rpow_neg_one] using hN
    exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mp hbad)
  rw [hl0] at hlim
  have hF0 : F 0 = 0 := zero_mul _
  have hR : ContinuousWithinAt F (Ioi (0 : ℝ)) 0 := by
    simpa only [ContinuousWithinAt, hF0] using hlim
  have hL : ContinuousWithinAt F (Iic (0 : ℝ)) 0 :=
    continuousWithinAt_const.congr (fun x hx => by simp [F, hz x hx]) hF0
  have h := hL.union hR
  rw [Iic_union_Ioi, continuousWithinAt_univ] at h
  exact h
