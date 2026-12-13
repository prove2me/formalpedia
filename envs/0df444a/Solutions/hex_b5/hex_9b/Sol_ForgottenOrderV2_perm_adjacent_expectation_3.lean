-- Prove2me | solution 3 for ForgottenOrderV2.perm_adjacent_expectation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:51.942097+00:00
-- url     : https://prove2.me/submissions/4eb7283b-1c84-4844-889d-14e8cbff1575

import Mathlib
import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2
theorem solution :
    allPerms3.length = 6 ∧
    (allPerms3.map (fun p => sgn3 0 1 p * sgn3 0 2 p)).sum = 2 ∧
    (allPerms3.map (fun p => sgn3 0 1 p * sgn3 1 2 p)).sum = -2 := by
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
