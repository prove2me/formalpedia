-- Prove2me | solution 3 for AirrF39SrgSedentariness.cert_shrikhande
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:29.53141+00:00
-- url     : https://prove2.me/submissions/5667aca3-3639-46c0-bdbe-553cf7dcfcf8

import Mathlib
import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness
theorem solution          : isSedentaryIntegralSrgNat 16  6   6  9 2 2 = true := by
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
