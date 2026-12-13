-- Prove2me | solution 2 for SpectralSidonCore.sym2_F13_noncomm_witness_size_14
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:24.841611+00:00
-- url     : https://prove2.me/submissions/fe024422-fbcf-43a1-b868-99cdf480b462

import Mathlib
import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore
theorem solution :
    allPairsDistinctSym2 13
      [(0, 12, 1), (1, 6, 3), (1, 11, 7), (3, 4, 2), (4, 0, 1), (4, 10, 3), (5, 8, 10),
       (6, 4, 2), (6, 8, 7), (7, 6, 10), (8, 8, 0), (9, 2, 4), (10, 4, 2), (12, 3, 6)] = true := by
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
