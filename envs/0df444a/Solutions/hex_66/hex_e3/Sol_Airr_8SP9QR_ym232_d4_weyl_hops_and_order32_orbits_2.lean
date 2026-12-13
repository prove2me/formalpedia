-- Prove2me | solution 2 for Airr_8SP9QR.ym232_d4_weyl_hops_and_order32_orbits
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:15.338049+00:00
-- url     : https://prove2.me/submissions/0e8416c4-8fae-4c4b-8799-3f18cbd33294

import Mathlib
theorem solution :
    (1 * 4 * 3 = 12 ∧ 2 * 6 * 6 = 72) ∧
    (4 ^ 4 = 256 ∧ 6 ^ 4 = 1296) ∧
    (564 + 130 + 140 = 834 ∧ 75 + 45 + 45 = 165) := by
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
