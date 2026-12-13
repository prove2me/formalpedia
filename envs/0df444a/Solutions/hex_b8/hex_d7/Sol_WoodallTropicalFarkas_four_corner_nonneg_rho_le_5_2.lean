-- Prove2me | solution 2 for WoodallTropicalFarkas.four_corner_nonneg_rho_le_5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:09.881572+00:00
-- url     : https://prove2.me/submissions/822d6a41-8521-46da-8f1c-abca6d6ea6dc

import Mathlib
import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas
theorem solution
    (phi md1 md2 md3 md4 md5 slack rho : Int)
    (hid : 5 * phi = md1 + md2 + 2 * md3 + 2 * md4 + md5 - 2 * rho + slack)
    (h1 : md1 >= 1) (h2 : md2 >= 1) (h3 : md3 >= 1) (h4 : md4 >= 1) (h5 : md5 >= 1)
    (hsl : slack >= 0) :
    (rho <= 5 -> phi >= 0) /\ (rho <= 3 -> phi >= 1) := by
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
