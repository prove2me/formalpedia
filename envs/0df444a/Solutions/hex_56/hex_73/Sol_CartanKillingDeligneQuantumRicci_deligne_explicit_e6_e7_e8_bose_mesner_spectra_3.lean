-- Prove2me | solution 3 for CartanKillingDeligneQuantumRicci.deligne_explicit_e6_e7_e8_bose_mesner_spectra
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:01.644042+00:00
-- url     : https://prove2.me/submissions/78180c6c-bdb2-4ecd-82c6-8a127d0805df

import Mathlib
theorem solution :
    (649 + 3 * (-215) + 3 * 25 + 73 = 19 * 8 ∧
     649 + 1 * (-215) - 1 * 25 - 73 = 7 * 48 ∧
     649 - (-215) - 25 + 73 = 19 * 48 ∧
     649 - 3 * (-215) + 3 * 25 - 73 = 27 * 48) ∧
    (14689 + 9 * (-1751) + 9 * 409 + 649 = 163 * 20 ∧
     14689 + 3 * (-1751) - 3 * 409 - 649 = 21 * 360 ∧
     14689 - (-1751) - 409 + 649 = 139 * 120 ∧
     14689 - 3 * (-1751) + 3 * 409 - 649 = 57 * 360) ∧
    (69931 + 15 * (-5165) + 15 * 1387 + 1891 = 947 * 16 ∧
     69931 + 5 * (-5165) - 5 * 1387 - 1891 = 35 * 1008 ∧
     69931 - (-5165) - 1387 + 1891 = 75 * 1008 ∧
     69931 - 3 * (-5165) + 3 * 1387 - 1891 = 87 * 1008) ∧
    (429841 + 27 * (-18159) + 27 * 5361 + 6481 = 1621 * 56 ∧
     429841 + 9 * (-18159) - 9 * 5361 - 6481 = 63 * 3360 ∧
     429841 - (-18159) - 5361 + 6481 = 401 * 1120 ∧
     429841 - 3 * (-18159) + 3 * 5361 - 6481 = 147 * 3360) := by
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
