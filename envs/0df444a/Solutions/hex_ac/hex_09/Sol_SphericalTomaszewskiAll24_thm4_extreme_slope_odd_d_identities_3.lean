-- Prove2me | solution 3 for SphericalTomaszewskiAll24.thm4_extreme_slope_odd_d_identities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:49.720561+00:00
-- url     : https://prove2.me/submissions/264b9338-84ae-4e5c-85b3-277c8116a77f

import Mathlib
import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24
theorem solution :
    (1 * 1 * 2 * 6 = 4 * 3 * 1) ∧
    (9 * 4 * 4 * 35 = 16 * 7 * 15 * 3) ∧
    (225 * 16 * 16 * 77 = 256 * 11 * 315 * 5) ∧
    (1225 * 64 * 32 * 1287 = 1024 * 15 * 3003 * 70) ∧
    (1 * 35 > 3 * 6 ∧ 3 * 77 > 5 * 35 ∧ 5 * 1287 > 70 * 77) := by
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
