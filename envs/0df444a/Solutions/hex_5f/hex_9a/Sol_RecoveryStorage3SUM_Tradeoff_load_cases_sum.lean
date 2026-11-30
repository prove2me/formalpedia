-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.load_cases_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:02:08.668958+00:00
-- url     : https://prove2.me/submissions/3be70b29-7b96-4235-86a8-565e51218c6f

import Mathlib

set_option autoImplicit false

theorem solution (n δ L e1 e2 e3 e4 : ℝ) (hL0 : 0 < L)
    (hL : 6 * n ^ δ * Real.log n ^ 2 ≤ L) (h1 : e1 ≤ n ^ 2)
    (h2 : e2 ≤ 2 / L * (n ^ δ * Real.log n ^ 2) * n ^ 2) (h3 : e3 ≤ n ^ 2 / 3)
    (h4 : e4 ≤ n ^ 2 / 3) :
    e2 ≤ n ^ 2 / 3 ∧ e1 + e2 + e3 + e4 ≤ 2 * n ^ 2 := by
  have hc : 2 / L * (n ^ δ * Real.log n ^ 2) * n ^ 2 ≤ n ^ 2 / 3 := by
    have hn2 : 0 ≤ n ^ 2 := sq_nonneg n
    rw [show 2 / L * (n ^ δ * Real.log n ^ 2) * n ^ 2 = (2 * (n ^ δ * Real.log n ^ 2)) / L * n ^ 2
      by ring]
    have : (2 * (n ^ δ * Real.log n ^ 2)) / L ≤ 1 / 3 := by
      rw [div_le_iff₀ hL0]; linarith
    nlinarith
  constructor
  · linarith
  · linarith
