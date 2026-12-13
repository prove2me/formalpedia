-- Prove2me | solution 2 for TwistedMassQcdCerts.all_twisted_mass_qcd_certificates_ok
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:03.791451+00:00
-- url     : https://prove2.me/submissions/8fa55869-925b-409e-bfdd-d449073a0fe1

import Mathlib
import Definitions.hex_cf.hex_75.Def_TwistedMassQcdCerts_86XVVW

open TwistedMassQcdCerts
theorem solution :
    check_1d_su2_twisted_mass = true ∧
    check_2d_midpoint_exact = true ∧
    check_4d_all_beta_ward = true ∧
    check_4d_bakry_emery_tm = true := by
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
