-- Prove2me | solution 2 for MinkowskiQuantumTE.thm4_integer_quaternion_H4_tetrahedron
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:20.716855+00:00
-- url     : https://prove2.me/submissions/b8af02fb-c4aa-4e62-bc87-eeefc91a46e9

import Mathlib
import Definitions.hex_d6.hex_37.Def_MinkowskiQuantumTangElphickCore_8X3BT0

open MinkowskiQuantumTE MinkowskiQuantumTE.ZQ MinkowskiQuantumTE.ZG
theorem solution :
    checkQ4Tetrahedron = true := by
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
