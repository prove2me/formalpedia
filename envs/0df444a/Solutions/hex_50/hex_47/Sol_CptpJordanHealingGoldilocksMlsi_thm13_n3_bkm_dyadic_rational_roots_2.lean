-- Prove2me | solution 2 for CptpJordanHealingGoldilocksMlsi.thm13_n3_bkm_dyadic_rational_roots
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:18.260883+00:00
-- url     : https://prove2.me/submissions/345ed74d-b2e0-406a-802d-b5b0577932dd

import Mathlib
import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi
theorem solution :
    fLin (-1) 6 13 8 = 0 ∧
    fQ1 (-1) 6 5 4 = 0 ∧ fQ1 (-1) 6 13 8 = 0 ∧
    fQ2 (-1) 6 1 1 = 0 ∧ fQ2 (-1) 6 11 8 = 0 ∧
    fCub (-1) 6 5 4 = 0 ∧ fCub (-1) 6 13 8 = 0 ∧ fCub (-1) 6 9 4 = 0 := by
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
