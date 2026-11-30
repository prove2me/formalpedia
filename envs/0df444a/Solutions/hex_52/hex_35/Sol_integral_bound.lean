-- Prove2me | solution 1 for integral_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:24:38.461415+00:00
-- url     : https://prove2.me/submissions/0d093532-bfcd-4c7e-8734-2bf81aa39b31

import Mathlib
import Definitions.hex_5b.hex_56.Def_SLT_LeastSquares_LinearRegression_IntegralBounds
import Theorems.hex_90.hex_5b.Thm_intermediate_integral_bound

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
theorem _root_.solution {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ) :
    (n : ℝ)⁻¹.sqrt * ∫ s in (0 : ℝ)..δ, Real.sqrt (d * Real.log (1 + 2 * δ / s)) ≤
    2 * δ * Real.sqrt ((d : ℝ) / n) := by
  -- Step 1: Change of variables via s = δu, so ∫₀^δ f(s) ds = δ ∫₀^1 f(δu) du
  have h_cov : ∫ s in (0 : ℝ)..δ, Real.sqrt (↑d * Real.log (1 + 2 * δ / s)) =
      δ * ∫ u in (0 : ℝ)..1, Real.sqrt (↑d * Real.log (1 + 2 * δ / (δ * u))) := by
    have := @intervalIntegral.mul_integral_comp_mul_left 0 1
        (fun s => Real.sqrt (↑d * Real.log (1 + 2 * δ / s))) δ
    simp only [mul_zero, mul_one] at this
    exact this.symm
  -- Step 2: Simplify 2δ/(δu) = 2/u on (0, 1]
  have h_simp : ∫ u in (0 : ℝ)..1, Real.sqrt (↑d * Real.log (1 + 2 * δ / (δ * u))) =
      ∫ u in (0 : ℝ)..1, Real.sqrt (↑d * Real.log (1 + 2 / u)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro u ⟨hu_pos, _⟩
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ
    field_simp
  -- Combine and apply intermediate_integral_bound
  rw [h_cov, h_simp]
  exact intermediate_integral_bound hn hd hδ
