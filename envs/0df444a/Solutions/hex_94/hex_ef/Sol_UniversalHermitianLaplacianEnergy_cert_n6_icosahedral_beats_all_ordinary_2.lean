-- Prove2me | solution 2 for UniversalHermitianLaplacianEnergy.cert_n6_icosahedral_beats_all_ordinary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:09.270373+00:00
-- url     : https://prove2.me/submissions/eebade2e-134e-42a1-878e-2760a4029909

import Mathlib
theorem solution :
    (38 ^ 2 < 40 ^ 2 ∧ 40 ^ 2 < 9 * (36 * 5)) ∧
    ((13416405 : Nat) ^ 2 < 180 * 1000000 ^ 2 ∧ 180 * 1000000 ^ 2 < (13416415 : Nat) ^ 2) := by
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
