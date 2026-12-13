-- Prove2me | solution 3 for Airr_8YNV8T.ym81_su3_strong_coupling_floor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:26.704483+00:00
-- url     : https://prove2.me/submissions/ebfffe7e-8699-4bf1-bcdf-409eb9ef4d7e

import Mathlib
import Definitions.hex_d2.hex_c7.Def_PolyakovSuscCerts_8YNV8T

open Airr_8YNV8T
theorem solution : ilt (SCALE / 9) (SCALE / 4) = true := by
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
