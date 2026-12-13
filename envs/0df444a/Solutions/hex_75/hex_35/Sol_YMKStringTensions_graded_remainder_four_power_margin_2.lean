-- Prove2me | solution 2 for YMKStringTensions.graded_remainder_four_power_margin
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:41:51.255708+00:00
-- url     : https://prove2.me/submissions/5db0b60a-0c81-4437-b071-347c5b1ff00c

import Mathlib
import Definitions.hex_de.hex_28.Def_KStringTensionCerts_8TBS0C

open YMKStringTensions
theorem solution (k q0 diff : Nat)
    (hq : 1 <= q0) (htri : k <= diff + q0) :
    k + 4 <= diff + 5 * q0 := by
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
