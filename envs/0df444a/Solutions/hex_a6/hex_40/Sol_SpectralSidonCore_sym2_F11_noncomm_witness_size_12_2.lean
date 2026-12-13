-- Prove2me | solution 2 for SpectralSidonCore.sym2_F11_noncomm_witness_size_12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:24.4009+00:00
-- url     : https://prove2.me/submissions/b518600d-6e7a-47de-9f1b-265e588842fe

import Mathlib
import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore
theorem solution :
    allPairsDistinctSym2 11
      [(0, 0, 2), (0, 0, 10), (1, 7, 8), (2, 9, 8), (3, 0, 0), (4, 1, 0),
       (6, 6, 0), (6, 10, 2), (7, 4, 6), (8, 3, 3), (9, 6, 7), (10, 3, 2)] = true := by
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
