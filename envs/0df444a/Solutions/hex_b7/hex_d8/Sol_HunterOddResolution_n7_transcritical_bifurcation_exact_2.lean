-- Prove2me | solution 2 for HunterOddResolution.n7_transcritical_bifurcation_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:59.156361+00:00
-- url     : https://prove2.me/submissions/de6413ef-73e5-4705-8804-3894dacbe8a7

import Mathlib
theorem solution :
    let h0 : Int := 1
    let h1 : Int := 6 - 4
    let h2 : Int := 21 - 6 * 4 + 16
    let h3 : Int := 56 - 21 * 4 + 6 * 16 - 64
    let h4 : Int := 126 - 56 * 4 + 21 * 16 - 6 * 64 + 256
    let norm2 : Int := 6 + 16
    h4 = 110 ∧ norm2 = 22 ∧
    h4 * 22 = 5 * norm2^2 ∧
    norm2 * (h3 + h2 + h1 + h0) = 4 * h4 ∧
    norm2 * (h3 - 4 * h2 + 16 * h1 - 64 * h0) = 4 * h4 * (-4) ∧
    norm2 * (h2 + 2 * h1 + 3 * h0) = 4 * h4 := by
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
