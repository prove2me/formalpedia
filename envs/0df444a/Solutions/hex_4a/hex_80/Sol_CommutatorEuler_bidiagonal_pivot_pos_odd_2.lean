-- Prove2me | solution 2 for CommutatorEuler.bidiagonal_pivot_pos_odd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:41:42.34038+00:00
-- url     : https://prove2.me/submissions/28897162-c98e-4474-b608-3a4ace27baeb

import Mathlib
import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler
theorem solution (d j r : Nat) (h : 2 * j + 1 ≤ d) :
    r + 1 ≤ d - (2 * j + 1) + r + 1 ∧ 2 * j + 1 ≤ d := by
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
