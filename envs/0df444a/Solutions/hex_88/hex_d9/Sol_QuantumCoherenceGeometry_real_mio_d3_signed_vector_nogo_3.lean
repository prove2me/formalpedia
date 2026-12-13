-- Prove2me | solution 3 for QuantumCoherenceGeometry.real_mio_d3_signed_vector_nogo
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:58.890213+00:00
-- url     : https://prove2.me/submissions/05fca3b9-c1d3-4a22-be10-bce667170d0f

import Mathlib
theorem solution (Z h12 h13 h23 : Int)
    (hm1 : 2 * (h12 + h13 + h23) ≤ Z)
    (hm2 : 2 * (-h12 - h13 + h23) ≤ Z)
    (hm3 : 2 * (-h12 + h13 - h23) ≤ Z)
    (hm4 : 2 * (h12 - h13 - h23) ≤ Z)
    (hp1 : 2 * (-h12 - h13 - h23) ≤ Z)
    (hp2 : 2 * (h12 + h13 - h23) ≤ Z)
    (hp3 : 2 * (h12 - h13 + h23) ≤ Z)
    (hp4 : 2 * (-h12 + h13 + h23) ≤ Z) :
    2 * (Int.natAbs h12 + Int.natAbs h13 + Int.natAbs h23 : Int) ≤ Z := by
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
