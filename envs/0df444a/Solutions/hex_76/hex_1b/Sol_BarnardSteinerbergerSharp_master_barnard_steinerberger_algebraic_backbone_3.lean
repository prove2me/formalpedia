-- Prove2me | solution 3 for BarnardSteinerbergerSharp.master_barnard_steinerberger_algebraic_backbone
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:38.771977+00:00
-- url     : https://prove2.me/submissions/ca6f734c-c909-4a9f-b7af-884ad0e66fd9

import Mathlib
theorem solution :
    (16 : Int) * 10240 < 6627 * 25 ∧
    (25 : Int) * 6 < 5 * 32 ∧
    (1 : Int) * 25 < 16 * 2 ∧
    (8055898520 : Int) * 100 < 87 * 10000000000 ∧
    (1 : Int) * 10000 < 2 * 5471 := by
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
