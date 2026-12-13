-- Prove2me | solution 2 for VariationalFreeEnergyCerts.all_21_variational_certs_valid
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:29.444268+00:00
-- url     : https://prove2.me/submissions/5f482314-43e2-4bd6-ac06-3f4e901e9a97

import Mathlib
import Definitions.hex_1d.hex_4b.Def_VariationalFreeEnergyCerts_9EQ96Z

open VariationalFreeEnergyCerts
theorem solution :
    allCerts.length = 21 ∧ allCerts.all certValid = true := by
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
