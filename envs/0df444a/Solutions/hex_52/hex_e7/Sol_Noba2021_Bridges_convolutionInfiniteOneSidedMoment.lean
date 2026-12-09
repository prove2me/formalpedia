-- Prove2me | solution 1 for Noba2021.Bridges.convolutionInfiniteOneSidedMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:35:23.481422+00:00
-- url     : https://prove2.me/submissions/8b8dc9e2-b601-41df-aeb6-23ad709c0871

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal MeasureTheory
set_option autoImplicit false

theorem solution (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (s : ℝ) (h : (∫⁻ z, ENNReal.ofReal (s*z) ∂μ) = ⊤) :
    (∫⁻ z, ENNReal.ofReal (s*z) ∂(μ ∗ ν)) = ⊤ := by
  let f (z : ℝ) := ENNReal.ofReal (s*z)
  have hf : Measurable f := by unfold f; fun_prop
  have B (y : ℝ) : (∫⁻ z, f (y+z) ∂μ) = ⊤ := by
    have H : (∫⁻ z, f z ∂μ) ≤ ∫⁻ z, f (y+z)+ENNReal.ofReal (-s*y) ∂μ := by
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (s*z) ≤ ENNReal.ofReal (s*(y+z))+ENNReal.ofReal (-s*y)
      have he : s*z = s*(y+z)+(-s*y) := by ring
      rw [he]
      exact ENNReal.ofReal_add_le
    rw [lintegral_add_right _ measurable_const,lintegral_const,measure_univ,mul_one] at H
    change (∫⁻ z, ENNReal.ofReal (s*z) ∂μ) ≤ _ at H
    rw [h,top_le_iff,ENNReal.add_eq_top] at H
    exact H.resolve_right ENNReal.ofReal_ne_top
  change (∫⁻ z, f z ∂(μ ∗ ν)) = _
  rw [Measure.conv_comm,Measure.lintegral_conv hf]
  simp_rw [B]
  rw [lintegral_const,measure_univ,mul_one]
