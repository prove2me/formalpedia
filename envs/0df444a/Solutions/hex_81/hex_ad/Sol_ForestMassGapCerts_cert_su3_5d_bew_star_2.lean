-- Prove2me | solution 2 for ForestMassGapCerts.cert_su3_5d_bew_star
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:37.071198+00:00
-- url     : https://prove2.me/submissions/1fe70fe3-88d2-4189-9d4a-b73d877a048b

import Mathlib
import Definitions.hex_5d.hex_eb.Def_ForestMassGapCerts_9NGAYK

open ForestMassGapCerts
theorem solution :
    checkBEW 5 113 500 307 200 3091 5000 661 10000 true 0 = true := by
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
