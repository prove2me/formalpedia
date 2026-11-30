-- Prove2me | solution 1 for Kyprianou.Ch05.weightedIntegralLinearV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:37:27.403+00:00
-- url     : https://prove2.me/submissions/cd15c037-9b9e-4063-9b10-c2c7a9a8996b

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.ConditionalProbability
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
set_option autoImplicit false

theorem solution
    {E : Type} [MeasurableSpace E] (μ : Measure E)
    (q r : E → ℝ) (hq : Measurable q) (hr : Measurable r)
    (hqpos : ∀ᵐ z ∂μ, 0 ≤ q z) (hrpos : ∀ᵐ z ∂μ, 0 ≤ r z)
    (hqfin : (∫⁻ z, ENNReal.ofReal (q z) ∂μ) < ⊤)
    (hrfin : (∫⁻ z, ENNReal.ofReal (r z) ∂μ) < ⊤)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫⁻ z, ENNReal.ofReal (a*q z+b*r z) ∂μ).toReal =
      a*(∫⁻ z, ENNReal.ofReal (q z) ∂μ).toReal +
      b*(∫⁻ z, ENNReal.ofReal (r z) ∂μ).toReal := by
  have he : (fun z => ENNReal.ofReal (a*q z+b*r z)) =ᵐ[μ]
      (fun z => ENNReal.ofReal a * ENNReal.ofReal (q z) +
        ENNReal.ofReal b * ENNReal.ofReal (r z)) := by
    filter_upwards [hqpos,hrpos] with z hz hw
    rw [ENNReal.ofReal_add (mul_nonneg ha hz) (mul_nonneg hb hw),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
  rw [lintegral_congr_ae he,lintegral_add_left (by fun_prop),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hqfin.ne)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hrfin.ne)]
  simp [ENNReal.toReal_mul,ha,hb]

