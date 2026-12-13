-- Prove2me | solution 2 for Ym149PolarImsStarControl.thm41a_star_control_values_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:13.874314+00:00
-- url     : https://prove2.me/submissions/8b059d67-7532-406a-939a-367c6d4918b2

import Mathlib
import Definitions.hex_54.hex_53.Def_PolarImsStarControlCerts_9TBVZG

open Ym149PolarImsStarControl
theorem solution : thm41aCheck = true := by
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
