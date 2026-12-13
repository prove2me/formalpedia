-- Prove2me | solution 2 for QuantumInertia.thm3_polynomial_ivt_inertia_signs
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:40.147249+00:00
-- url     : https://prove2.me/submissions/5a725a2b-7238-491a-a510-4d31958225e8

import Mathlib
import Definitions.hex_0f.hex_ec.Def_QuantumInertiaCore_9XBB64

open QuantumInertia QuantumInertia.ZG
theorem solution :
    (evalQ (-3) > 0 ∧ evalQ 0 < 0 ∧ evalQ 1 > 0) ∧
    (evalP (-3) = 73 ∧ evalP (-3) > 0 ∧ evalP 0 < 0 ∧ evalP 1 > 0 ∧ evalP 2 < 0 ∧ evalP 3 = 13 ∧ evalP 3 > 0) ∧
    (evalR (-3) < 0 ∧ evalR 0 > 0 ∧ evalR 1 < 0 ∧ evalR 3 > 0) := by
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
