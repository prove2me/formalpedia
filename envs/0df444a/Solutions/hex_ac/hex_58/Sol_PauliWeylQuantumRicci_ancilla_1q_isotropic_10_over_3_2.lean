-- Prove2me | solution 2 for PauliWeylQuantumRicci.ancilla_1q_isotropic_10_over_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:01.424386+00:00
-- url     : https://prove2.me/submissions/e2ead7f4-02fa-4814-ab48-fd59c039a5fe

import Mathlib
import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci
theorem solution :
    ancillaA1 1 1 1 1 0 = 6 ∧
    ancillaB1 1 1 1 1 0 = 20 ∧
    3 * ancillaB1 1 1 1 1 0 = 10 * ancillaA1 1 1 1 1 0 ∧
    3 * ancillaB1 1 1 1 1 0 < 12 * ancillaA1 1 1 1 1 0 := by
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
