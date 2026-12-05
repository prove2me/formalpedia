-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.laplaceMGFRightLimitZero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:43:24.421392+00:00
-- url     : https://prove2.me/submissions/cf34ba2d-a10c-4366-9ec4-bfddfc1b0a7d

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set
open scoped Topology
set_option autoImplicit false

/-- The moment generating function is right continuous at zero when
    the random variable has a finite exponential moment at one. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (hM : Measurable Y)
    (hI : Integrable (fun w => Real.exp (Y w)) P) :
    Tendsto (fun b : ℝ => ∫ w, Real.exp (b*Y w) ∂P)
      (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
  have hNear : ∀ᶠ b : ℝ in 𝓝[>] 0, b ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have hB : Tendsto (fun b : ℝ => ∫ w, Real.exp (b*Y w) ∂P)
      (𝓝[>] 0) (𝓝 (∫ _ : Ω, (1 : ℝ) ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w => 1+Real.exp (Y w))
    · exact Eventually.of_forall fun b =>
        (Real.continuous_exp.measurable.comp (measurable_const.mul hM)).aestronglyMeasurable
    · filter_upwards [hNear] with b hb
      exact Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
        by_cases hy : 0 ≤ Y w
        · have hY : b * Y w ≤ Y w := mul_le_of_le_one_left hy hb.2.le
          linarith [Real.exp_le_exp.mpr hY]
        · have hY : b * Y w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.1.le (le_of_not_ge hy)
          linarith [Real.exp_le_one_iff.mpr hY,Real.exp_nonneg (Y w)]
    · exact (integrable_const (1 : ℝ)).add hI
    · exact Eventually.of_forall fun w => by
        have hc : Continuous (fun b : ℝ => Real.exp (b*Y w)) :=
          Real.continuous_exp.comp (continuous_id.mul continuous_const)
        simpa only [zero_mul,Real.exp_zero] using
          (hc.continuousAt (x := (0 : ℝ))).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using hB
