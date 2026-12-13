-- Prove2me | solution 3 for Airr_8DCR4W.DerandSunflowerSharp.extended_golay_odd_krawtchouk_tightness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:30.574993+00:00
-- url     : https://prove2.me/submissions/926e3026-1234-4950-9cce-d08b7f0d4b1f

import Mathlib
import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ
theorem solution :
    sumBinom 23 3 = 2048 ∧
    2 * sumBinom 23 3 = 4096 ∧
    sumBinom 24 3 = 2325 ∧
    binom 23 3 = 1771 ∧
    4096 = 2325 + 1771 ∧
    sumBinom 24 4 = 12951 ∧
    binom 23 4 = 8855 ∧
    12951 = 4096 + 8855 := by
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
