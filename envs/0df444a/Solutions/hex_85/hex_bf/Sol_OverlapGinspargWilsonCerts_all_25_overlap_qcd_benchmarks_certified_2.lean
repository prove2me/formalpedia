-- Prove2me | solution 2 for OverlapGinspargWilsonCerts.all_25_overlap_qcd_benchmarks_certified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:03.654927+00:00
-- url     : https://prove2.me/submissions/b450abb2-eaf5-4b0f-93f5-8de4b15fca80

import Mathlib
import Definitions.hex_f8.hex_cd.Def_OverlapGinspargWilsonCerts_8PGVM8

open OverlapGinspargWilsonCerts
theorem solution :
    check_eps_max_2d_4d = true /\
    check_table1_locality = true /\
    check_table2_free_energy = true /\
    check_table3_force = true := by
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
