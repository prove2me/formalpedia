-- Prove2me | solution 2 for DiracSpectralMomentsCerts.thm_row_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:36.402894+00:00
-- url     : https://prove2.me/submissions/210e998f-3d77-4afb-a4b6-8cb9b542e00b

import Mathlib
import Definitions.hex_6c.hex_07.Def_DiracSpectralMomentsCerts_8TMSC6

open DiracSpectralMomentsCerts
theorem solution : ieq (table1.length + table2.length + table3.length) 22 = true := by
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
