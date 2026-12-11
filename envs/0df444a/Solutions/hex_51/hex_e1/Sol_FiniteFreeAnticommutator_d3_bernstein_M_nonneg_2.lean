-- Prove2me | solution 2 for FiniteFreeAnticommutator.d3_bernstein_M_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:42:46.509212+00:00
-- url     : https://prove2.me/submissions/b0488a79-c7d4-42d6-ba59-adda5209e73d

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

theorem solution (x y : Int) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    let ta := 1 + x
    let u  := 1 - y
    0 ≤ ta * ta * ta * (u * u + 2) - 9 * ta * ta * u +
        ta * (6 * u * u + 3) - u * u * u - 2 * u := by
  intro ta u
  have e : ta * ta * ta * (u * u + 2) - 9 * ta * ta * u +
        ta * (6 * u * u + 3) - u * u * u - 2 * u =
      (2 + (1 - y) * (1 - y)) * (x * x * x) + 3 * y * (1 + y) * (x * x) + 9 * (y * y) * x + (y * y) * (4 + y) := by
    simp only [ta, u]; ring
  rw [e]
  have h1 : 0 ≤ 2 + (1 - y) * (1 - y) := by nlinarith [mul_self_nonneg (1 - y)]
  have := mul_nonneg h1 (pow_nonneg hx 3)
  have h2 : 0 ≤ 3 * y * (1 + y) * (x * x) := by positivity
  have h3 : 0 ≤ 9 * (y * y) * x := by positivity
  have h4 : 0 ≤ (y * y) * (4 + y) := by positivity
  nlinarith [pow_succ x 2, pow_two x]
