-- Prove2me | solution 1 for LefebvreLemmas.ineq_imo1995_p2
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:46:30.729481+00:00
-- url     : https://prove2.me/submissions/3b64768a-729b-47e1-9e7b-576037346812

import Mathlib

set_option autoImplicit false

private lemma term (p s : ℝ) (hs : 0 < s) : p - s / 4 ≤ p ^ 2 / s := by
  rw [le_div_iff₀ hs]
  nlinarith [sq_nonneg (p - s / 2)]

private lemma amgm3 (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (h : p * q * r = 1) :
    3 ≤ p + q + r := by
  have hs0 : 0 ≤ p + q + r := by linarith
  have hs : 27 ≤ (p + q + r) ^ 3 := by
    nlinarith [mul_nonneg hs0 (sq_nonneg (p - q)), mul_nonneg hs0 (sq_nonneg (q - r)),
      mul_nonneg hs0 (sq_nonneg (r - p)), mul_nonneg hp.le (sq_nonneg (q - r)),
      mul_nonneg hq.le (sq_nonneg (r - p)), mul_nonneg hr.le (sq_nonneg (p - q))]
  nlinarith [sq_nonneg (p + q + r + 3 / 2)]

theorem solution (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (habc : a * b * c = 1) :
    3 / 2 ≤ 1 / (a ^ 3 * (b + c)) + 1 / (b ^ 3 * (c + a)) + 1 / (c ^ 3 * (a + b)) := by
  have e1 : 1 / (a ^ 3 * (b + c)) = (b * c) ^ 2 / (c * a + a * b) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have : (b * c) ^ 2 * (a ^ 3 * (b + c)) = (a * b * c) ^ 2 * (c * a + a * b) := by ring
    rw [this, habc]
    ring
  have e2 : 1 / (b ^ 3 * (c + a)) = (c * a) ^ 2 / (a * b + b * c) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have : (c * a) ^ 2 * (b ^ 3 * (c + a)) = (a * b * c) ^ 2 * (a * b + b * c) := by ring
    rw [this, habc]
    ring
  have e3 : 1 / (c ^ 3 * (a + b)) = (a * b) ^ 2 / (b * c + c * a) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have : (a * b) ^ 2 * (c ^ 3 * (a + b)) = (a * b * c) ^ 2 * (b * c + c * a) := by ring
    rw [this, habc]
    ring
  rw [e1, e2, e3]
  have t1 := term (b * c) (c * a + a * b) (by positivity)
  have t2 := term (c * a) (a * b + b * c) (by positivity)
  have t3 := term (a * b) (b * c + c * a) (by positivity)
  have h3 := amgm3 (b * c) (c * a) (a * b) (by positivity) (by positivity) (by positivity)
    (by have : b * c * (c * a) * (a * b) = (a * b * c) ^ 2 := by ring
        rw [this, habc]; norm_num)
  linarith
