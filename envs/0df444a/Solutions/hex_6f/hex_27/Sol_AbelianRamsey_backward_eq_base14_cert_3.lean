-- Prove2me | solution 3 for AbelianRamsey.backward_eq_base14_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:06.357476+00:00
-- url     : https://prove2.me/submissions/c87a6588-ad53-4eab-966a-9340fad9c114

import Mathlib
import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey
theorem solution :
    enumBackward 14 =
      [[1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1],
       [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]] := by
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
