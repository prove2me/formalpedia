-- Prove2me | solution 3 for Airr_8QKBGF.SchurGramHouseholderPEnergy.thm4_dual_polar_2A5_dir1_refutes_11_10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:50.940834+00:00
-- url     : https://prove2.me/submissions/d2692923-c014-4efa-97b3-39b54f9398d7

import Mathlib
import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy
theorem solution :
    (610343 : Nat) ^ 10 ≤ 42 ^ 11 * 10000 ^ 10 ∧
    (112115 : Nat) ^ 10 ≤ 9 ^ 11 * 10000 ^ 10 ∧
    2 * 3 ^ 11 * 10000 ^ 10 ≤ 35887 ^ 10 ∧
    2 * 21 ^ 11 * 10000 ^ 10 ≤ 305172 ^ 10 ∧
    616 * 35887 + 22 * 305172 < 1 * 610343 + 252 * 112115 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
