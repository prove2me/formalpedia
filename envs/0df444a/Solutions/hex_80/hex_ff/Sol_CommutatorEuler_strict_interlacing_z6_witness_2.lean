-- Prove2me | solution 2 for CommutatorEuler.strict_interlacing_z6_witness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:57.714484+00:00
-- url     : https://prove2.me/submissions/42b52cf9-2337-488e-9991-2efabd380747

import Mathlib
import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler
theorem solution :
    let rO := fun (n d : Int) => 112 * n * n * n - 3780 * n * n * d + 2250 * n * d * d - 40 * d * d * d
    let rU := fun (n d : Int) => 14 * n * n * n - 540 * n * n * d + 375 * n * d * d - 8 * d * d * d
    (rO 0 1 < 0) ∧ (rO 1 50 > 0) ∧ (rO 1 2 > 0) ∧ (rO 3 5 < 0) ∧ (rO 33 1 < 0) ∧ (rO 35 1 > 0) ∧
    (rU 1 50 < 0) ∧ (rU 1 2 > 0) ∧ (rU 3 5 > 0) ∧ (rU 7 10 < 0) ∧ (rU 35 1 < 0) ∧ (rU 40 1 > 0) := by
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
