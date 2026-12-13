-- Prove2me | solution 2 for PauliWeylQuantumRicci.depolarizing_d_exact_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:20.026796+00:00
-- url     : https://prove2.me/submissions/d862e5d2-6033-42be-9b7d-937702666089

import Mathlib
import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci
theorem solution :
    (2 * 2 * (2 + 3)) * 3 = 10 * (2 * (2 + 1)) ∧
    (3 * 3 * (3 + 3)) * 4 = 27 * (2 * (3 + 1)) ∧
    (4 * 4 * (4 + 3)) * 5 = 56 * (2 * (4 + 1)) ∧
    (8 * 8 * (8 + 3)) * 9 = 352 * (2 * (8 + 1)) := by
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
