-- Prove2me | solution 2 for MesonBaryonOziCerts.hadron_mass_floors_ok
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:22.105846+00:00
-- url     : https://prove2.me/submissions/53415f08-45ec-4780-a98a-7a12db6498f1

import Mathlib
import Definitions.hex_3e.hex_d3.Def_MesonBaryonOziCerts_83795P

open MesonBaryonOziCerts
theorem solution : check_hadron_mass_floors = true := by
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
