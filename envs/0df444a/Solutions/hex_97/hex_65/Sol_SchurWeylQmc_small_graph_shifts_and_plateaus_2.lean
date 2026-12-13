-- Prove2me | solution 2 for SchurWeylQmc.small_graph_shifts_and_plateaus
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:07.203315+00:00
-- url     : https://prove2.me/submissions/46078614-566d-4e8e-a71f-7132d34a528c

import Mathlib
import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc
theorem solution :
    (5 - 4 : Int) = 1 ∧
    (6 - 5 : Int) = 1 ∧
    (9 - 7 : Int) = 2 ∧
    (6 * (6 + 1) / 2 : Nat) = 21 ∧
    (6 * (6 + 2) / 2 : Nat) = 24 ∧
    (6 * (6 + 3) / 2 : Nat) = 27 := by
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
