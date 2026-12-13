-- Prove2me | solution 2 for Conway99Terwilliger.six_orbit_orthogonality_P_rows
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:19.059481+00:00
-- url     : https://prove2.me/submissions/80038bf9-8ef1-492f-b2bf-a3632b721d1b

import Mathlib
import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger
theorem solution :
    -- Eigenvalues of O_0..O_5 on [1, 35, 14, 21, 6, 7] satisfy weighted sum = 0
    (1 : Int) * 1 + 35 * 1 + 14 * 1 + 21 * 1 + 6 * 1 + 7 * 1 = 84 ∧
    (1 : Int) * 2 + 35 * 0 + 14 * 2 + 21 * (-2) + 6 * 2 + 7 * 0 = 0 ∧
    (1 : Int) * 1 + 35 * (-1) + 14 * 1 + 21 * 1 + 6 * 1 + 7 * (-1) = 0 ∧
    (1 : Int) * 20 + 35 * (-2) + 14 * (-4) + 21 * 0 + 6 * 6 + 7 * 10 = 0 ∧
    (1 : Int) * 20 + 35 * 2 + 14 * (-4) + 21 * 0 + 6 * 6 + 7 * (-10) = 0 ∧
    (1 : Int) * 40 + 35 * 0 + 14 * 4 + 21 * 0 + 6 * (-16) + 7 * 0 = 0 := by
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
