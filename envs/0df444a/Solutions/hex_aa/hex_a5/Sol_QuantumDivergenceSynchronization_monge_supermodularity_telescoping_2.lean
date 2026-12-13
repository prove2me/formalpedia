-- Prove2me | solution 2 for QuantumDivergenceSynchronization.monge_supermodularity_telescoping
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:46.347853+00:00
-- url     : https://prove2.me/submissions/8be36380-a9d6-448c-9a0d-02317389cd10

import Mathlib
theorem solution (m11 m12 m13 m14 m21 m22 m23 m24 : Int) :
    (m11 - m13 - m21 + m23) = (m11 - m12 - m21 + m22) + (m12 - m13 - m22 + m23) ∧
    (m11 - m14 - m21 + m24) = (m11 - m12 - m21 + m22) + (m12 - m13 - m22 + m23) + (m13 - m14 - m23 + m24) := by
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
