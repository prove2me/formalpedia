-- Prove2me | solution 2 for MirrorRPWBHKCerts.cert_thm3_triple_cancel_su2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:27.467822+00:00
-- url     : https://prove2.me/submissions/d210c585-452c-4ebc-ab3a-cb548d8b481c

import Mathlib
import Definitions.hex_07.hex_46.Def_MirrorRPWBHKCerts_97CT2S

open MirrorRPWBHKCerts
theorem solution : check_thm3_triple_cancel_su2 = true := by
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
