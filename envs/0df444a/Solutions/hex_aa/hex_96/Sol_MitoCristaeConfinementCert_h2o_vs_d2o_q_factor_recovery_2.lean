-- Prove2me | solution 2 for MitoCristaeConfinementCert.h2o_vs_d2o_q_factor_recovery
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:59.111485+00:00
-- url     : https://prove2.me/submissions/6bc92b29-32cc-43ca-a08d-1d3206780e1c

import Mathlib
import Definitions.hex_9b.hex_7b.Def_MitoCristaeConfinementCert_9VMSN2

open MitoCristaeConfinementCert
theorem solution :
    -- Gamma_W = 1 (pure aqueous limit)
    178 = 89 * 2 /\
    2 * 175 = 5 * 70 /\
    176 = 88 * 2 /\
    -- Gamma_W = 5/6 (C14-C16: Q_loss = 6 * eps' / (5 * eps''))
    6 * 178 * 5 = 534 * (5 * 2) /\
    6 * 175 = 3 * (5 * 70) /\
    6 * 176 * 5 = 528 * (5 * 2) /\
    -- Recovery ratio > 35x both with dispersive eps' (528/15 = 35.2) and uniform eps' = 1.75 (exact 35x)
    528 > 35 * 15 /\
    70 = 35 * 2 := by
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
