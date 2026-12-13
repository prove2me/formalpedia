-- Prove2me | solution 2 for GaussianEllipticWickTuran.rank_k_staircase_strict_separation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:24.314098+00:00
-- url     : https://prove2.me/submissions/d2ac48d0-a6c4-4046-ae97-5e99674a89cd

import Mathlib
import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran
theorem solution :
    (1 : Int) * 10000 < 2 * 5236 ∧
    52360 < 52448 ∧
    52448 < 53370 ∧
    5337 < 5870 ∧
    5870 < 5996 ∧
    5996 * 5 < 3 * 10000 ∧
    3 * 10000 < 5 * 6212 ∧
    6212 < 6268 ∧
    6268 * 25 < 16 * 10000 ∧
    16 * 10000 < 25 * 6494 ∧
    6494 < 6541 ∧
    6541 < 6623 ∧
    6623 * 3 < 2 * 10000 ∧
    2 * 1000000 < 3 * 666885 := by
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
