-- Prove2me | solution 3 for AirrF39SrgSedentariness.cert_sporadic_noncayley_srgs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:13.360566+00:00
-- url     : https://prove2.me/submissions/32ccb142-214e-4bd2-8f54-55b0e1439660

import Mathlib
import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness
theorem solution :
    (1 + 28 + 21 = 50 ∧ 7 + 28 * 2 = 21 * 3 ∧ 7 * 7 + 28 * 4 + 21 * 9 = 50 * 7 ∧ 28 ≥ 21 + 2) ∧
    (1 + 77 + 22 = 100 ∧ 22 + 77 * 2 = 22 * 8 ∧ 22 * 22 + 77 * 4 + 22 * 64 = 100 * 22 ∧ 77 ≥ 22 + 2) ∧
    (1 + 252 + 22 = 275 ∧ 112 + 252 * 2 = 22 * 28 ∧ 112 * 112 + 252 * 4 + 22 * 784 = 275 * 112 ∧ 252 ≥ 22 + 2) := by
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
