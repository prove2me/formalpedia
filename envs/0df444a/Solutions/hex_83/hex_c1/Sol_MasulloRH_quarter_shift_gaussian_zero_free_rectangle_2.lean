-- Prove2me | solution 2 for MasulloRH.quarter_shift_gaussian_zero_free_rectangle
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T01:33:05.703255+00:00
-- url     : https://prove2.me/submissions/a44654e6-99db-46cc-a29d-f8fe3103c569

import Theorems.hex_0e.hex_ef.Thm_MasulloRH_uniform_gaussian_mass_bound_for_separated_zeta_zeros
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators

private theorem singleton_threshold :
    (64 / 7 + 4 / (10 : ℝ) ^ 2) / 32000000000 < Real.exp (- (549 / 25 : ℝ)) := by
  have exp_bound : Real.exp 22 ≤ (2719 / 1000 : ℝ) ^ 22 := by
    rw [show (22 : ℝ) = ((22 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le
      (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  have inv_bound : 1 / ((2719 / 1000 : ℝ) ^ 22) ≤ 1 / Real.exp 22 :=
    one_div_le_one_div_of_le (Real.exp_pos 22) exp_bound
  have small_exp : (26 / 25 : ℝ) ≤ Real.exp (1 / 25) := by
    convert Real.add_one_le_exp (1 / 25) using 1 <;> norm_num
  calc
    _ < (26 / 25 : ℝ) * (1 / ((2719 / 1000 : ℝ) ^ 22)) := by norm_num
    _ ≤ (26 / 25 : ℝ) * (1 / Real.exp 22) :=
      mul_le_mul_of_nonneg_left inv_bound (by norm_num)
    _ ≤ Real.exp (1 / 25) * Real.exp (-22) := by
      rw [Real.exp_neg, ← one_div]
      exact mul_le_mul_of_nonneg_right small_exp (by positivity)
    _ = Real.exp (- (549 / 25 : ℝ)) := by
      rw [← Real.exp_add]
      norm_num

theorem solution (s : ℂ) (hl : (9 / 16 : ℝ) ≤ s.re)
    (hr : s.re ≤ (15 / 16 : ℝ)) (hi : |s.im| ≤ (133 / 20 : ℝ)) :
    riemannZeta s ≠ 0 := by
  intro hz
  have hseparated (i j : Fin 1) : i < j → (10 : ℝ) * ((j.val : ℝ) - i.val) ≤ s.im - s.im := by
    intro hij
    fin_cases i
    fin_cases j
    exact (lt_irrefl _ hij).elim
  have total := MasulloRH.uniform_gaussian_mass_bound_for_separated_zeta_zeros
    (fun _ : Fin 1 => s) 10 (by norm_num) (fun _ => hl) (fun _ => hr)
    (fun _ => hz) hseparated
  have cap : Real.exp ((s.re ^ 2 - s.im ^ 2) / 2) ≤
      (64 / 7 + 4 / (10 : ℝ) ^ 2) / 32000000000 := by
    simpa only [Fin.sum_univ_one] using total
  have imag_sq : s.im ^ 2 ≤ (133 / 20 : ℝ) ^ 2 := by
    rw [← sq_abs s.im]
    exact pow_le_pow_left₀ (abs_nonneg s.im) hi 2
  have real_sq : (9 / 16 : ℝ) ^ 2 ≤ s.re ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hl 2
  have exp_lower : Real.exp (- (549 / 25 : ℝ)) ≤ Real.exp ((s.re ^ 2 - s.im ^ 2) / 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [imag_sq, real_sq]
  exact (not_lt_of_ge cap) (singleton_threshold.trans_le exp_lower)
