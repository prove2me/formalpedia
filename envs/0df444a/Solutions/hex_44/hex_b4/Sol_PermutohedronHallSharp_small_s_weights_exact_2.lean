-- Prove2me | solution 2 for PermutohedronHallSharp.small_s_weights_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:46:00.783277+00:00
-- url     : https://prove2.me/submissions/d332955d-49e4-4a1c-bab5-652c2bdd32fb

import Mathlib
import Definitions.hex_71.hex_f8.Def_PermutohedronHallSharp_8JCTNF

open PermutohedronHallSharp
theorem solution :
    (116 = omegaA 2 ∧ 2 * 116 ≤ 2 * twoRhsA 1 1) ∧
    (123 + 123 = omegaA 3 ∧ 2 * 123 ≤ 3 * twoRhsA 1 2) ∧
    (124 + 144 + 124 = omegaA 4 ∧ 2 * 124 ≤ 4 * twoRhsA 1 3 ∧ 2 * 144 ≤ 6 * twoRhsA 2 2) ∧
    (145 + 140 + 140 + 145 = omegaA 5 ∧ 2 * 145 ≤ 5 * twoRhsA 1 4 ∧ 2 * 140 ≤ 10 * twoRhsA 2 3) ∧
    (240 + 120 + 30 + 120 + 240 = omegaA 6 ∧
      2 * 240 ≤ 6 * twoRhsA 1 5 ∧ 2 * 120 ≤ 15 * twoRhsA 2 4 ∧ 2 * 30 ≤ 20 * twoRhsA 3 3) := by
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
