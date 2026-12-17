-- Prove2me | solution 1 for AnonPricingLarge.equation_14
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:27:42.733479+00:00
-- url     : https://prove2.me/submissions/a3e79cab-06ca-45ee-b3f6-37923cd1ea93
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_72.hex_1c.Thm_AnonPricingLarge_single_unit_series
import Theorems.hex_32.hex_82.Thm_AnonPricingLarge_single_unit_revenue_enclosure
import Theorems.hex_d3.hex_48.Thm_AnonPricingLarge_limiting_revenue_comparison

open AnonPricingLarge
open scoped ENNReal
theorem solution :
    (∀ k : ℕ, 1 ≤ k → rho k ≤ rho 1) ∧
    (∀ x : ℝ, 1 < x → DStar 1 x = 1 - 1 / x) ∧
    (∀ x : ℝ, 1 < x → RStar 1 x = -x * Real.log (1 - 1 / x)) ∧
    (∀ x : ℝ, 1 < x → HasSum (fun s : ℕ => 1 / ((s : ℝ) + 1) * x ^ (-(s : ℤ))) (RStar 1 x)) ∧
    (∀ x : ℝ, 1 < x →
      HasSum (fun s : ℕ => (s : ℝ) / ((s : ℝ) + 1) ^ 2 * x ^ (-((s : ℤ) + 1))) (QStar 1 x)) ∧
    rho 1 = ENNReal.ofReal V1 ∧
    2.47615 ≤ V1 ∧ V1 < 2.47625 := by
  obtain ⟨hmax, heq⟩ := limiting_revenue_comparison
  exact ⟨hmax, fun x hx => (single_unit_series x hx).1,
    fun x hx => (single_unit_series x hx).2.1, fun x hx => (single_unit_series x hx).2.2.1,
    fun x hx => (single_unit_series x hx).2.2.2, heq, single_unit_revenue_enclosure⟩
