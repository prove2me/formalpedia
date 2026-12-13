-- Prove2me | solution 3 for ThooftVorticesCerts.all_24_benchmarks_passed
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.56+00:00
-- url     : https://prove2.me/submissions/c783525c-c0f9-459e-869c-d6be862e4794

import Mathlib
import Definitions.hex_6a.hex_92.Def_ThooftVorticesCerts_9H78SM

open ThooftVorticesCerts
theorem solution :
    (checkKraftConstants &&
     (table1Rows.length + table2Rows.length + table3Rows.length == 24) &&
     checkAllList checkStripRow table1Rows &&
     checkAllList checkJensenRow table2Rows &&
     checkAllList checkExact2DRow table3Rows) = true := by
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
