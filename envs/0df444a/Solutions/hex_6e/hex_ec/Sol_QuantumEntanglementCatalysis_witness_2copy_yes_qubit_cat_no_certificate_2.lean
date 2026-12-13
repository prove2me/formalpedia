-- Prove2me | solution 2 for QuantumEntanglementCatalysis.witness_2copy_yes_qubit_cat_no_certificate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:01.59004+00:00
-- url     : https://prove2.me/submissions/5352e0e8-2a37-4f9d-94d4-fbec8818070c

import Mathlib
theorem solution (u v : Int) (hu : 0 < u) (huv : u ≤ v) :
    -- p not majorized by q:
    (47 + 42 > 71 + 14) ∧
    -- Conflict between L_1 = 18/71 and U_5 = 1/4: 18 * 4 = 72 > 71 = 1 * 71
    18 * 4 > 71 * 1 ∧
    -- Consequently no x = u/v in (0, 1] satisfies 71*u >= 18*v and 4*u <= v:
    ¬ (18 * v ≤ 71 * u ∧ 4 * u ≤ v) ∧
    -- Explicit qutrit catalyst c_3 = (9, 3, 1)/13 (scaled by 1300):
    -- p x c_3 sorted: (423, 378, 141, 126, 81, 47, 42, 27, 18, 9, 6, 2), sum = 1300
    -- q x c_3 sorted: (639, 213, 126, 126, 71, 42, 42, 14, 14, 9, 3, 1), sum = 1300
    (423 ≤ 639) ∧ (801 ≤ 852) ∧ (942 ≤ 978) ∧ (1068 ≤ 1104) ∧
    (1149 ≤ 1175) ∧ (1196 ≤ 1217) ∧ (1238 ≤ 1259) ∧ (1265 ≤ 1273) ∧
    (1283 ≤ 1287) ∧ (1292 ≤ 1296) ∧ (1298 ≤ 1299) ∧
    (423 + 378 + 141 + 126 + 81 + 47 + 42 + 27 + 18 + 9 + 6 + 2 = 1300) ∧
    (639 + 213 + 126 + 126 + 71 + 42 + 42 + 14 + 14 + 9 + 3 + 1 = 1300) := by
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
