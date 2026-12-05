-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.negative_support_real_mgf_analytic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:38:02.294322+00:00
-- url     : https://prove2.me/submissions/6dd43b33-0997-4376-beee-05795f124639

import Mathlib.Probability.Moments.MGFAnalytic

set_option autoImplicit false
open Set Filter Topology ProbabilityTheory MeasureTheory

/-- The moment-generating function of a nonpositive random variable on
    a finite measure is real analytic at every strictly positive tilt. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (f : Ω → ℝ) (hm : AEMeasurable f μ) (hNeg : f ≤ᵐ[μ] 0) :
    AnalyticOnNhd ℝ (fun c => ∫ w, Real.exp (c*f w) ∂μ) (Ioi 0) := by
  have hI : Ioi (0 : ℝ) ⊆ integrableExpSet f μ := by
    intro c hc
    have hNonneg : 0 ≤ c := (show 0 < c from hc).le
    change Integrable (fun w => Real.exp (c * f w)) μ
    refine (integrable_const (1 : ℝ)).mono' (Real.measurable_exp.comp_aemeasurable
      (aemeasurable_const.mul hm)).aestronglyMeasurable ?_
    filter_upwards [hNeg] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hNonneg hw)
  show AnalyticOnNhd ℝ (mgf f μ) (Ioi 0)
  exact analyticOnNhd_mgf.mono fun c hc =>
    mem_interior_iff_mem_nhds.mpr (mem_of_superset (Ioi_mem_nhds hc) hI)
