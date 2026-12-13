-- Prove2me | solution 2 for K33Gr24D4KPCerts.cert_thm1_k33_homotopy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:21.658165+00:00
-- url     : https://prove2.me/submissions/d4a31b19-b5b5-41ee-9eab-58bd6d803119

import Mathlib
import Definitions.hex_18.hex_1e.Def_K33Gr24D4KPCerts_98CV2W

open K33Gr24D4KPCerts
theorem solution : check_thm1_k33_homotopy = true := by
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
