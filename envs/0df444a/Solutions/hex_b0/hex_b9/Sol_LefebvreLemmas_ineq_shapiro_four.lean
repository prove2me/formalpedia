-- Prove2me | solution 1 for LefebvreLemmas.ineq_shapiro_four
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:49:02.916616+00:00
-- url     : https://prove2.me/submissions/ac67322c-9413-4c77-be5f-fc9c3b09b659

import Mathlib

set_option autoImplicit false

theorem solution (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    2 ≤ a / (b + c) + b / (c + d) + c / (d + a) + d / (a + b) := by
  have key : (a + b + c + d) ^ 2 / (a * (b + c) + b * (c + d) + c * (d + a) + d * (a + b)) ≤
      a ^ 2 / (a * (b + c)) + b ^ 2 / (b * (c + d)) + c ^ 2 / (c * (d + a)) +
        d ^ 2 / (d * (a + b)) := by
    have := Finset.sq_sum_div_le_sum_sq_div Finset.univ ![a, b, c, d]
      (g := ![a * (b + c), b * (c + d), c * (d + a), d * (a + b)])
      (by intro i _; fin_cases i <;> simp <;> positivity)
    simpa [Fin.sum_univ_four, add_assoc] using this
  have e1 : a ^ 2 / (a * (b + c)) = a / (b + c) := by rw [sq, mul_div_mul_left _ _ ha.ne']
  have e2 : b ^ 2 / (b * (c + d)) = b / (c + d) := by rw [sq, mul_div_mul_left _ _ hb.ne']
  have e3 : c ^ 2 / (c * (d + a)) = c / (d + a) := by rw [sq, mul_div_mul_left _ _ hc.ne']
  have e4 : d ^ 2 / (d * (a + b)) = d / (a + b) := by rw [sq, mul_div_mul_left _ _ hd.ne']
  rw [e1, e2, e3, e4] at key
  have hD : 0 < a * (b + c) + b * (c + d) + c * (d + a) + d * (a + b) := by positivity
  have h2 : 2 ≤ (a + b + c + d) ^ 2 / (a * (b + c) + b * (c + d) + c * (d + a) + d * (a + b)) := by
    rw [le_div_iff₀ hD]
    nlinarith [sq_nonneg (a - c), sq_nonneg (b - d)]
  linarith
