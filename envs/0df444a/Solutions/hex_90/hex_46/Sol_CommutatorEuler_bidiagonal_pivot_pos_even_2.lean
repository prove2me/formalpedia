-- Prove2me | solution 2 for CommutatorEuler.bidiagonal_pivot_pos_even
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:40:39.238022+00:00
-- url     : https://prove2.me/submissions/e8654b1d-4ece-441b-8ffb-b387e5ac6f06

import Mathlib
import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler
theorem solution (d j r : Nat) (h : 2 * j ≤ d) :
    r + 1 ≤ d - 2 * j + r + 1 ∧ 2 * j ≤ d := by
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
