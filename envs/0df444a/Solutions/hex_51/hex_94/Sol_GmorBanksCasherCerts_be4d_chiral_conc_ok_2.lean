-- Prove2me | solution 2 for GmorBanksCasherCerts.be4d_chiral_conc_ok
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:16.411406+00:00
-- url     : https://prove2.me/submissions/c4aa7ada-7f3d-42ae-b8a1-60e8270c2c83

import Mathlib
import Definitions.hex_6b.hex_ba.Def_GmorBanksCasherCerts_9H5998

open GmorBanksCasherCerts
theorem solution : checkBE4DChiralConc = true := by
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
