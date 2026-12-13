-- Prove2me | solution 1 for Helfgott.log_z_ge_15_6_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T05:36:45.173201+00:00
-- url     : https://prove2.me/submissions/2a6440a5-c83a-43e8-89d3-1a9e6ecacf39

import Mathlib
open Real

set_option maxHeartbeats 800000

theorem solution (z : ℝ) (hz : 2.16e20 ≤ z) :
    15.6 ≤ Real.log (z ^ (1 / 3 : ℝ)) := by
  have hzpos : 0 < z := by norm_num at hz ⊢; linarith
  have hrpow : Real.log (z ^ (1 / 3 : ℝ)) = Real.log z / 3 := by
    rw [Real.log_rpow hzpos]
    ring
  rw [hrpow]
  have hlogmono : Real.log (2.16e20 : ℝ) ≤ Real.log z := Real.log_le_log (by norm_num) hz
  suffices (46.8 : ℝ) ≤ Real.log (2.16e20 : ℝ) by linarith
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have he1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have h46 : Real.exp (46 : ℝ) < (2.7182818286 : ℝ) ^ 46 := by
    calc Real.exp (46 : ℝ) = (Real.exp 1) ^ (46 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
      _ < (2.7182818286 : ℝ) ^ (46 : ℕ) := by gcongr
  have h08 : Real.exp (0.8 : ℝ) < 9/4 := by
    have hb := Real.exp_bound (by norm_num : |(0.8 : ℝ)| ≤ 1) (by norm_num : 0 < (10 : ℕ))
    -- hb : |exp 0.8 - S| ≤ R  ==> exp 0.8 ≤ S + R
    have hle : Real.exp (0.8 : ℝ) ≤ (∑ m ∈ Finset.range 10, (0.8 : ℝ)^m / m.factorial) +
        (0.8 : ℝ)^10 * ((11 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) := by
      have habs := abs_le.mp hb
      linarith
    have hnum : (∑ m ∈ Finset.range 10, (0.8 : ℝ)^m / m.factorial) +
        (0.8 : ℝ)^10 * ((11 : ℝ) / ((Nat.factorial 10 : ℝ) * 10)) < 9/4 := by norm_num
    exact lt_of_le_of_lt hle hnum
  have hmul : Real.exp 46 * Real.exp (0.8 : ℝ) < (2.7182818286 : ℝ) ^ 46 * (9/4 : ℝ) := by
    calc Real.exp 46 * Real.exp (0.8 : ℝ) < Real.exp 46 * (9/4 : ℝ) := mul_lt_mul_of_pos_left h08 (Real.exp_pos _)
      _ < (2.7182818286 : ℝ) ^ 46 * (9/4 : ℝ) := mul_lt_mul_of_pos_right h46 (by norm_num)
  have hnum : (2.7182818286 : ℝ) ^ 46 * (9/4 : ℝ) < 2.16e20 := by norm_num
  have hexp : Real.exp (46.8 : ℝ) < 2.16e20 := by
    calc Real.exp (46.8 : ℝ) = Real.exp 46 * Real.exp (0.8 : ℝ) := by norm_num [← Real.exp_add]
      _ < (2.7182818286 : ℝ) ^ 46 * (9/4 : ℝ) := hmul
      _ < 2.16e20 := hnum
  exact hexp.le
