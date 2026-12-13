-- Prove2me | solution 2 for Airr_990R48.ym94_table2_2plus1_ud_neg_valid
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:22.130031+00:00
-- url     : https://prove2.me/submissions/fa9dfbf4-9617-4444-946a-444a6c473164

import Mathlib
import Definitions.hex_68.hex_e6.Def_OffDiagonalFlavorCerts_990R48

open Airr_990R48
theorem solution : allCheck check2P1 table2 = true := by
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
