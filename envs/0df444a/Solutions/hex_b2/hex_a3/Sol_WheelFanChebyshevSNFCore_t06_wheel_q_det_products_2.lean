-- Prove2me | solution 2 for WheelFanChebyshevSNFCore.t06_wheel_q_det_products
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:17.138697+00:00
-- url     : https://prove2.me/submissions/7d706e7b-bebb-40ca-9ca2-a98e15106b1b

import Mathlib
import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore
theorem solution :
    3 * 48 = 4 * 4 * fib 4 ^ 2 ∧
    5 * 5 * 20 = 4 * 5 * fib 5 ^ 2 ∧
    8 * 8 * 24 = 4 * 6 * fib 6 ^ 2 ∧
    2 * 34 * 612 = 4 * 9 * fib 9 ^ 2 ∧
    48 * 144 * 144 = 4 * 12 * fib 12 ^ 2 := by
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
