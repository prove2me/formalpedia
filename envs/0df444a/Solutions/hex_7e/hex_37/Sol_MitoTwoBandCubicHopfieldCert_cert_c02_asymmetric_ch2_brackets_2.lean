-- Prove2me | solution 2 for MitoTwoBandCubicHopfieldCert.cert_c02_asymmetric_ch2_brackets
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:23.458372+00:00
-- url     : https://prove2.me/submissions/35386e51-11cb-44ed-8be8-88cbbd1b4973

import Mathlib
import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X

open MitoTwoBandCubicHopfieldCert
theorem solution :
    Q3_factored (707 * 707) 865 854 875 90 154 < 0 /\
    0 < Q3_factored (708 * 708) 865 854 875 90 154 /\
    0 < Q3_factored (859 * 859) 865 854 875 90 154 /\
    Q3_factored (860 * 860) 865 854 875 90 154 < 0 /\
    Q3_factored (1063 * 1063) 865 854 875 90 154 < 0 /\
    0 < Q3_factored (1064 * 1064) 865 854 875 90 154 := by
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
