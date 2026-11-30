-- Prove2me | solution 1 for MetricTSPSublinear.discretization_parameters
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:08:17.240986+00:00
-- url     : https://prove2.me/submissions/6cc7ef81-1a4f-4f25-abd8-740d5ba3f5c7

import Mathlib

theorem solution (Mhat ε lam a n : ℝ) (hM : 0 < Mhat) (hε : 0 < ε) (hn : 0 < n) :
    9 * n * (ε * Mhat / (100 * n)) ≤ ε * Mhat ∧
    2 * Mhat / (ε * Mhat / (100 * n)) = 200 * n / ε ∧
    lam * (Mhat * n ^ (-1 + a / 10)) / (ε * Mhat / (100 * n)) = 100 * lam / ε * n ^ (a / 10) ∧
    n ^ (1 / 3 : ℝ) * (n * (100 * lam / ε * n ^ (a / 10))) / (ε * (200 * n / ε)) =
      lam / (2 * ε) * n ^ (1 / 3 + a / 10) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hM0 : Mhat ≠ 0 := hM.ne'
  have hε0 : ε ≠ 0 := hε.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 9 * n * (ε * Mhat / (100 * n)) = 9 / 100 * (ε * Mhat) := by field_simp
    rw [this]; nlinarith [mul_pos hε hM]
  · field_simp; norm_num
  · have e : n ^ (-1 + a / 10) = n ^ (a / 10) / n := by
      rw [Real.rpow_add hn, Real.rpow_neg_one]; ring
    rw [e]; field_simp
  · have e : n ^ (1 / 3 + a / 10) = n ^ (1 / 3 : ℝ) * n ^ (a / 10) := Real.rpow_add hn _ _
    rw [e]; field_simp; ring
