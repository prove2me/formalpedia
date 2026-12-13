-- Prove2me | solution 2 for ConjectureCSharpExt.exact_order_degree_and_min_primes_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.061822+00:00
-- url     : https://prove2.me/submissions/06b22573-95fb-4ac7-946f-7cc2955a8817

import Mathlib
import Definitions.hex_28.hex_b3.Def_ConjectureCSharpExt_94DRKF

open ConjectureCSharpExt
theorem solution :
    ((G_riad == 24024018365307903996616487269711275) &&
     (G_min  == 11086309765822174351713554400) &&
     (D_riad == 15598479159081) &&
     (D_min  == 45576272196) &&
     (32 * G_riad == 37^5 * G_min) &&
     (4 * D_riad == 37^2 * D_min) &&
     (firstSixOrd5Primes == [2, 3, 7, 13, 17, 23])) = true := by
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
