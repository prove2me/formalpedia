-- Prove2me | solution 2 for WheelFanChebyshevSNFCore.t05_wheel_q_gcds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:30.059439+00:00
-- url     : https://prove2.me/submissions/d557f251-b89e-45bb-9af1-ca0dabf13b94

import Mathlib
import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore
theorem solution :
    Nat.gcd (4 * 4) (fib 4) = 1 ∧
    Nat.gcd (4 * 5) (fib 5) = 5 ∧
    Nat.gcd (4 * 6) (fib 6) = 8 ∧
    Nat.gcd (4 * 9) (fib 9) = 2 ∧
    Nat.gcd (4 * 10) (fib 10) = 5 ∧
    Nat.gcd (4 * 12) (fib 12) = 48 := by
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
