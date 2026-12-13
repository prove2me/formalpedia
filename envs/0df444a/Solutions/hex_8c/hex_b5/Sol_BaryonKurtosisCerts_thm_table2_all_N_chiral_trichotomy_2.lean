-- Prove2me | solution 2 for BaryonKurtosisCerts.thm_table2_all_N_chiral_trichotomy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:08.141424+00:00
-- url     : https://prove2.me/submissions/c7f61f49-268f-4337-8150-c88a4d6bcac9

import Mathlib
import Definitions.hex_9d.hex_f3.Def_BaryonKurtosisCerts_9Z1B4R

open BaryonKurtosisCerts
theorem solution : checkTable2 = true := by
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
