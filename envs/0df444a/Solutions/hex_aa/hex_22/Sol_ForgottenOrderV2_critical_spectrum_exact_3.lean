-- Prove2me | solution 3 for ForgottenOrderV2.critical_spectrum_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:12.17892+00:00
-- url     : https://prove2.me/submissions/da3812d2-b09e-499a-adec-8d8984afd33c

import Mathlib
import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2
theorem solution :
    let q_id : Int := 0
    let q_pauli_x3 : Int := -64
    let l_sym : Int := 0
    let l_anti : Int := 64
    (q_id * 3 - (l_sym * 3) / 4 = 0) ∧
    (q_id * 3 - (l_anti * 3) / 4 = -48) ∧
    (q_pauli_x3 - (l_sym * 3) / 4 = -64) ∧
    (q_pauli_x3 - (l_anti * 3) / 4 = -112) ∧
    (1 + 1 + 3 + 3 = 8) := by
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
