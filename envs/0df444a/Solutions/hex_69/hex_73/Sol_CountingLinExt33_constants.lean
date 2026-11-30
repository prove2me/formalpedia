-- Prove2me | solution 1 for CountingLinExt33.constants
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T04:08:18.052169+00:00
-- url     : https://prove2.me/submissions/116758e8-c76b-47a6-946c-2c4cae9e4429

import Mathlib

theorem solution :
    (∀ j : ℕ, 1 ≤ j → j ≤ 5 →
      ((2 : ℝ) ^ j + 1) ^ ((1 : ℝ) / ((j : ℝ) + 1)) ≤ (33 : ℝ) ^ ((1 : ℝ) / 6)) ∧
    (10 * (6 / 5 : ℝ) ^ 6 = 93312 / 3125 ∧ (93312 / 3125 : ℝ) < 33) ∧
    ((33 : ℝ) ^ ((1 : ℝ) / 6) < 1.79096 ∧ (1.79096 : ℝ) < 1.791) := by
  refine ⟨?_, by norm_num, ?_, by norm_num⟩
  · intro j h1 h5
    interval_cases j
    · refine le_of_pow_le_pow_left₀ (by norm_num : 12 ≠ 0) (by positivity) ?_
      rw [← Real.rpow_natCast _ 12, ← Real.rpow_natCast ((33 : ℝ) ^ _) 12,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      norm_num
    · refine le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (by positivity) ?_
      rw [← Real.rpow_natCast _ 6, ← Real.rpow_natCast ((33 : ℝ) ^ _) 6,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      norm_num
    · refine le_of_pow_le_pow_left₀ (by norm_num : 12 ≠ 0) (by positivity) ?_
      rw [← Real.rpow_natCast _ 12, ← Real.rpow_natCast ((33 : ℝ) ^ _) 12,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      norm_num
    · refine le_of_pow_le_pow_left₀ (by norm_num : 30 ≠ 0) (by positivity) ?_
      rw [← Real.rpow_natCast _ 30, ← Real.rpow_natCast ((33 : ℝ) ^ _) 30,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
      norm_num
    · norm_num
  · refine lt_of_pow_lt_pow_left₀ 6 (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
