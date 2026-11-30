-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.heavy_miss
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:22:35.991289+00:00
-- url     : https://prove2.me/submissions/fa0b20f4-5a0d-47f0-8098-87412ef6a3ff

import Mathlib

set_option autoImplicit false

theorem solution (n δ cnt : ℝ) (k : ℕ) (hn : 0 < n) (hc0 : 0 ≤ cnt) (hcn : cnt ≤ n)
    (hk : 3 * n ^ (1 - δ) ≤ k) (hcnt : n ^ δ * Real.log n ^ 2 ≤ cnt) :
    (1 - cnt / n) ^ k ≤ Real.exp (-(k * cnt / n)) ∧
      Real.exp (-(k * cnt / n)) ≤ Real.exp (-(3 * Real.log n ^ 2)) ∧
      Real.exp (-(3 * Real.log n ^ 2)) = n ^ (-(3 * Real.log n)) := by
  have hx0 : 0 ≤ cnt / n := div_nonneg hc0 hn.le
  have hx1 : cnt / n ≤ 1 := (div_le_one hn).mpr hcn
  refine ⟨?_, ?_, ?_⟩
  · calc (1 - cnt / n) ^ k ≤ Real.exp (-(cnt / n)) ^ k :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) k
      _ = Real.exp (-(k * cnt / n)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  · apply Real.exp_le_exp.mpr
    have hpow : n ^ (1 - δ) * n ^ δ = n := by
      rw [← Real.rpow_add hn]; simp
    have hl : 0 ≤ Real.log n ^ 2 := sq_nonneg _
    have h1 : 3 * Real.log n ^ 2 * n = 3 * n ^ (1 - δ) * (n ^ δ * Real.log n ^ 2) := by
      rw [show 3 * n ^ (1 - δ) * (n ^ δ * Real.log n ^ 2) =
        3 * (n ^ (1 - δ) * n ^ δ) * Real.log n ^ 2 by ring, hpow]; ring
    have h2 : 3 * n ^ (1 - δ) * (n ^ δ * Real.log n ^ 2) ≤ (k : ℝ) * cnt :=
      mul_le_mul hk hcnt (by positivity) (by positivity)
    have h3 : 3 * Real.log n ^ 2 ≤ k * cnt / n := by
      rw [le_div_iff₀ hn]; linarith
    linarith
  · rw [Real.rpow_def_of_pos hn]; congr 1; ring
