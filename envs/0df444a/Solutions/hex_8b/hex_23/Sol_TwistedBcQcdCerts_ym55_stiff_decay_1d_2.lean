-- Prove2me | solution 2 for TwistedBcQcdCerts.ym55_stiff_decay_1d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:14.182893+00:00
-- url     : https://prove2.me/submissions/cf808718-d347-4d79-b99c-0d6298bb7dbe

import Mathlib
import Definitions.hex_37.hex_24.Def_TwistedBcQcdCerts_91NRJ4

open TwistedBcQcdCerts
theorem solution : stiffDecay1D = true := by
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
