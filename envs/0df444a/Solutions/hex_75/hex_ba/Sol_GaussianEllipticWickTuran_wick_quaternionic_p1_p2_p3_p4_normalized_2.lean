-- Prove2me | solution 2 for GaussianEllipticWickTuran.wick_quaternionic_p1_p2_p3_p4_normalized
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:15.449377+00:00
-- url     : https://prove2.me/submissions/a4eab094-20a1-4a97-9f72-6890d66fad8f

import Mathlib
import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran
theorem solution :
    (2 + 1 : Int) = 3 ∧
    (3 + 6 + 1 : Int) = 10 ∧
    (4 + 18 + 12 + 1 : Int) = 35 ∧
    (5 + 40 + 60 + 20 + 1 : Int) = 126 := by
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
