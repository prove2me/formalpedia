-- Prove2me | solution 1 for intermediate_integral_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:44:47.327043+00:00
-- url     : https://prove2.me/submissions/bafacbde-e701-44b4-bf7d-b13b795b72c5

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Theorems.hex_98.hex_67.Thm_integral_constant_lt_two

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution
    {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    {δ : ℝ} (hδ : 0 < δ) :
    (n : ℝ)⁻¹.sqrt * (δ * ∫ u in (0 : ℝ)..1, Real.sqrt (d * Real.log (1 + 2 / u))) ≤
    2 * δ * Real.sqrt ((d : ℝ) / n) := by
  -- Factor out √d from the integral
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h_sqrt_factor : ∀ u, Real.sqrt (d * Real.log (1 + 2 / u)) =
      Real.sqrt d * Real.sqrt (Real.log (1 + 2 / u)) := fun u => by
    by_cases hlog : 0 ≤ Real.log (1 + 2 / u)
    · exact Real.sqrt_mul (Nat.cast_nonneg d) _
    · push Not at hlog
      have h1 : Real.sqrt (d * Real.log (1 + 2 / u)) = 0 := by
        apply Real.sqrt_eq_zero'.mpr
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) (le_of_lt hlog)
      have h2 : Real.sqrt (Real.log (1 + 2 / u)) = 0 := by
        apply Real.sqrt_eq_zero'.mpr
        exact le_of_lt hlog
      simp [h1, h2]
  simp_rw [h_sqrt_factor]
  rw [intervalIntegral.integral_const_mul]
  -- Rearrange: √(n⁻¹) * (δ * (√d * ∫...)) = δ * √(d/n) * ∫...
  have h_rearrange : (n : ℝ)⁻¹.sqrt * (δ * (Real.sqrt d * ∫ u in (0 : ℝ)..1,
      Real.sqrt (Real.log (1 + 2 / u)))) =
      δ * Real.sqrt ((d : ℝ) / n) * ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u)) := by
    have hsqrt_div : Real.sqrt ((d : ℝ) / n) = Real.sqrt d / Real.sqrt n := by
      rw [Real.sqrt_div (Nat.cast_nonneg d)]
    have hsqrt_inv : (n : ℝ)⁻¹.sqrt = 1 / Real.sqrt n := by
      rw [Real.sqrt_inv n, one_div]
    rw [hsqrt_inv, hsqrt_div]
    ring
  rw [h_rearrange]
  -- Apply the integral bound
  have hint := integral_constant_lt_two
  have hcalc : δ * Real.sqrt ((d : ℝ) / n) * ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u))
      < 2 * δ * Real.sqrt ((d : ℝ) / n) := by
    calc δ * Real.sqrt ((d : ℝ) / n) * ∫ u in (0 : ℝ)..1, Real.sqrt (Real.log (1 + 2 / u))
        < δ * Real.sqrt ((d : ℝ) / n) * 2 := by
          apply mul_lt_mul_of_pos_left hint
          apply mul_pos hδ
          apply Real.sqrt_pos.mpr
          exact div_pos hd_pos hn_pos
        _ = 2 * δ * Real.sqrt ((d : ℝ) / n) := by ring
  exact le_of_lt hcalc
