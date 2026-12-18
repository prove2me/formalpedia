-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_5_2_segment_potential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:11.097467+00:00
-- url     : https://prove2.me/submissions/f9891c98-9173-41af-a887-dac83da87e4a

import Mathlib

theorem solution (c : ℝ → ℝ) (σ u a : ℝ)
    (haff : ∀ t ∈ Set.Icc 0 u, c (σ + t) = a * t + c σ) (y : ℝ) (hy0 : 0 ≤ y) (hyu : y ≤ u) :
    ∫ t in (0 : ℝ)..y, c (σ + t) = a / 2 * y ^ 2 + c σ * y ∧
    HasDerivAt (fun z => a / 2 * z ^ 2 + c σ * z) (c σ + a * y) y ∧
    c σ + a * y = c (σ + y) := by
  refine ⟨?_, ?_, ?_⟩
  · have hcongr : ∫ t in (0 : ℝ)..y, c (σ + t) = ∫ t in (0 : ℝ)..y, (a * t + c σ) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hy0] at ht
      exact haff t ⟨ht.1, ht.2.trans hyu⟩
    rw [hcongr, intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      integral_id, intervalIntegral.integral_const]
    · simp only [smul_eq_mul]; ring
    · exact (continuous_const.mul continuous_id).intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
  · have h1 : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    have := (h1.const_mul (a / 2)).add ((hasDerivAt_id y).const_mul (c σ))
    have e : (fun z => a / 2 * z ^ 2 + c σ * z) =
        (fun y => a / 2 * y ^ 2) + fun y => c σ * id y := by
      funext z; simp
    rw [e]; exact this.congr_deriv (by ring)
  · rw [haff y ⟨hy0, hyu⟩]; ring
