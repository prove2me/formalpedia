-- Prove2me | solution 2 for MitoCristaeConfinementCert.mito_71_87_lst_oscillator_floor_and_wlo_bracket
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:52.218982+00:00
-- url     : https://prove2.me/submissions/e5f03ac4-c895-4d82-899f-66b9cabf4440

import Mathlib
import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert
theorem solution :
    1264 * 1264 = 1597696 /\
    4 * 1597696 = 6390784 /\
    6177 * 6177 = 38155329 /\
    25 * 6390784 > 4 * 38155329 /\
    7569 * 5041 + 6390784 = 44546113 /\
    9400 * 9400 * 5041 < 44546113 * 10000 /\
    44546113 * 10000 < 9401 * 9401 * 5041 := by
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
