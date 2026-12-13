-- Prove2me | solution 2 for HunterOddResolution.beta_gamma_stein_master_exact_grid
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.098944+00:00
-- url     : https://prove2.me/submissions/4930d421-28d1-4ec3-a879-caef484c71f6

import Mathlib
theorem solution :
    let check_k2 (a b t : Int) : Prop :=
      let A := a + 1
      let B := b + 1
      let ht3_x6 := A * (A + 1) * (A + 2) - 3 * A * (A + 1) * B * t
                    + 3 * A * B * (B + 1) * t^2 - B * (B + 1) * (B + 2) * t^3
      let ht2_x2 := A * (A + 1) - 2 * A * B * t + B * (B + 1) * t^2
      let ht1_x1 := A - B * t
      ht3_x6 + 3 * (t - 1) * ht2_x2 = (a - b * t) * ht2_x2 + 2 * (a + b + 3) * t * ht1_x1
    check_k2 2 1 2 ∧ check_k2 3 2 3 ∧ check_k2 5 1 4 ∧
    check_k2 7 3 5 ∧ check_k2 10 9 2 ∧ check_k2 1 1 7 := by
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
