-- Prove2me | solution 2 for PlancherelHookResolventSharp.wn_order5_vanishing_coeff_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:11.202117+00:00
-- url     : https://prove2.me/submissions/a8982ff6-7951-4926-a277-a92213ef6a82

import Mathlib
import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp
theorem solution (n : Int) :
    (-n^4 - 10*n^3 - 35*n^2 - 50*n - 24)
    + (5*n^4 + 44*n^3 + 121*n^2 + 94*n - 24)
    + (-10*n^4 - 92*n^3 - 255*n^2 - 131*n + 228)
    + (10*n^4 + 112*n^3 + 437*n^2 + 668*n + 288)
    + (-5*n^4 - 74*n^3 - 418*n^2 - 1081*n - 1093)
    + (n^4 + 20*n^3 + 150*n^2 + 500*n + 625) = 0 := by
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
