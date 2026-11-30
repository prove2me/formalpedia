-- Prove2me | solution 1 for AgnosticTNS.Aux.R617.log_depth_copy_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:08:31.891301+00:00
-- url     : https://prove2.me/submissions/c51d78aa-26dd-4e17-b579-043ddfb10eaf

import Mathlib

theorem solution (d χ c n : ℕ) (hd : 2 ≤ d) (hχ : 1 < χ) (L ε : ℝ) (hε : 0 < ε) :
    ((χ : ℝ) ^ c) ^ 6 * (d : ℝ) ^ 4 * (n : ℝ) ^ 3 * L /
        ((Real.logb d ((χ : ℝ) ^ c)) ^ 3 * (ε ^ 2 / 4) ^ 4) =
      256 * ((d : ℝ) ^ 4 * (χ : ℝ) ^ (6 * c) * (n : ℝ) ^ 3 * L /
        (((c : ℝ) * Real.logb d χ) ^ 3 * ε ^ 8)) := by
  rw [Real.logb_pow, ← pow_mul]
  have hε8 : ε ^ 8 ≠ 0 := by positivity
  by_cases hc : (c : ℝ) * Real.logb d χ = 0
  · rw [hc]; simp
  · field_simp
    ring
