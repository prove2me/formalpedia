-- Prove2me | solution 3 for DualChowExtensions.wd_barrier_sharp_rank4_and_nullity4_certs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:15.683489+00:00
-- url     : https://prove2.me/submissions/6eba2bf2-8387-476b-9263-8bda07460cd7

import Mathlib
import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions
theorem solution :
    -- (1) r = 4, h = 11, j = 0, λ_h = 19/20: 28/275 * 7/15 - 17/55 * 26/165 = -18/15125
    (28 : Int) * 7 * (55 * 165) - 17 * 26 * (275 * 15) = -18 * (275 * 15 * 55 * 165 / 15125)
    ∧ (28 : Int) * 7 * (55 * 165) < 17 * 26 * (275 * 15)
    -- (2) r = 8, h = 11 (nullity 4), j = 0, λ_h = 3/4: 59/110 * 14/5 - 8/11 * 114/55 = -17/3025
    ∧ (59 : Int) * 14 * (11 * 55) - 8 * 114 * (110 * 5) = -17 * (110 * 5 * 11 * 55 / 3025)
    ∧ (59 : Int) * 14 * (11 * 55) < 8 * 114 * (110 * 5) := by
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
