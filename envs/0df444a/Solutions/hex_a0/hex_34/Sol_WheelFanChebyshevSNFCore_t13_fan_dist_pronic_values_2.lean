-- Prove2me | solution 2 for WheelFanChebyshevSNFCore.t13_fan_dist_pronic_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:58.960805+00:00
-- url     : https://prove2.me/submissions/dbaefea5-021b-48aa-86cb-8ba5d134ac5c

import Mathlib
import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore
theorem solution :
    (4 / 2) * (4 / 2 + 1) = 6 ∧
    (6 / 2) * (6 / 2 + 1) = 12 ∧
    (8 / 2) * (8 / 2 + 1) = 20 ∧
    (10 / 2) * (10 / 2 + 1) = 30 ∧
    (12 / 2) * (12 / 2 + 1) = 42 := by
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
