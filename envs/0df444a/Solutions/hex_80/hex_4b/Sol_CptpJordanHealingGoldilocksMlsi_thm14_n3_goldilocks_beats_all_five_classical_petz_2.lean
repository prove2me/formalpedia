-- Prove2me | solution 2 for CptpJordanHealingGoldilocksMlsi.thm14_n3_goldilocks_beats_all_five_classical_petz
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:57.716797+00:00
-- url     : https://prove2.me/submissions/b8ba4c22-0712-4ea3-b90b-101a0995bf0a

import Mathlib
import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi
theorem solution :
    -- SLD (0): Q2 min root < 4/5 < 12/11
    73 * 73 < 25 * 219 ∧
    -- HARM (-1/2): fCub(-1/2, 9/10) < 0 < fCub(-1/2, 19/20) => min root < 19/20 < 12/11
    fCub (-1) 2 9 10 < 0 ∧ fCub (-1) 2 19 20 > 0 ∧
    -- WY (-1/8): Q2 min root < 1 < 12/11
    512 < 825 ∧
    -- BKM (-1/6): exact root 1 < 12/11
    fQ2 (-1) 6 1 1 = 0 ∧
    -- KMS (-1/4): Q2 min root < 12/11
    2 * 73 * 73 < 121 * 123 := by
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
