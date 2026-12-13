-- Prove2me | solution 3 for QuantumAllostery.T09_K1_ceiling_rationalization
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:52.580683+00:00
-- url     : https://prove2.me/submissions/acb41bc6-8cb6-48ae-94ea-e7f214c51648

import Mathlib
theorem solution :
    (3 * 3 - 4 * 2 : Int) = 1 ∧
    -- Exact rational bracket: 4 - 2*sqrt(2) in (11715/10000, 11716/10000)
    -- <=> 2*sqrt(2) in (28284/10000, 28285/10000) <=> 8 in (2.8284^2, 2.8285^2)
    (28284 * 28284 : Int) < 8 * 10000 * 10000 ∧
    (8 * 10000 * 10000 : Int) < (28285 * 28285 : Int) := by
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
