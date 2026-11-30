-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.load_cases_34
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:09:12.979366+00:00
-- url     : https://prove2.me/submissions/42ae7f99-513b-4e45-b024-f06bfc9e1448

import Mathlib

set_option autoImplicit false

theorem solution (n δ κ L : ℝ) (hn : 1 < n) (hκ : 0 ≤ κ) (hL : 6 * n ^ δ * Real.log n ^ 2 ≤ L) :
    n ^ (3 : ℝ) * (κ / (n ^ (2 - δ) * Real.log n ^ 2)) = κ * n ^ (1 + δ) / Real.log n ^ 2 ∧
      n ^ (4 : ℝ) * (κ / (n ^ (2 - δ) * Real.log n ^ 2)) * (2 / L) ≤
        κ * n ^ (2 : ℝ) / (3 * Real.log n ^ 4) := by
  have hn0 : 0 < n := by linarith
  have hl : 0 < Real.log n := Real.log_pos hn
  have hnd : 0 < n ^ (2 - δ) := Real.rpow_pos_of_pos hn0 _
  have hd : 0 < n ^ δ := Real.rpow_pos_of_pos hn0 _
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have e3 : n ^ (3 : ℝ) = n ^ (2 - δ) * n ^ (1 + δ) := by
    rw [← Real.rpow_add hn0]; congr 1; ring
  have e4 : n ^ (4 : ℝ) = n ^ (2 - δ) * (n ^ δ * n ^ (2 : ℝ)) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]; congr 1; ring
  constructor
  · rw [e3]; field_simp
  · rw [e4]
    have hn2 : 0 < n ^ (2 : ℝ) := Real.rpow_pos_of_pos hn0 _
    have key : n ^ (2 - δ) * (n ^ δ * n ^ (2 : ℝ)) * (κ / (n ^ (2 - δ) * Real.log n ^ 2)) * (2 / L)
        = 2 * κ * n ^ δ * n ^ (2 : ℝ) / (Real.log n ^ 2 * L) := by
      field_simp
    rw [key, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 0 ≤ κ * n ^ (2 : ℝ) * Real.log n ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hL h1]
