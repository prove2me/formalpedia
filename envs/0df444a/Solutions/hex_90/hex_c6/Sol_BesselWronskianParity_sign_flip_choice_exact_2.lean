-- Prove2me | solution 2 for BesselWronskianParity.sign_flip_choice_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:22.610008+00:00
-- url     : https://prove2.me/submissions/20effb03-c034-4b25-98ef-2c15695e5250

import Mathlib
import Definitions.hex_8e.hex_85.Def_BesselWronskianParity_9X38F6

open BesselWronskianParity
theorem solution
    (c3 eps rho : Int)
    (hc3_lo : -rho < 4 * c3) (hc3_hi : 4 * c3 < rho)
    (heps_pos : 0 < eps) (heps_hi : 4 * eps < rho) :
    let hp := -c3 + eps
    let hm := -c3 - eps
    (-rho < 2 * hp ∧ 2 * hp < rho)
    ∧ (-rho < 2 * hm ∧ 2 * hm < rho)
    ∧ (c3 + hp = eps ∧ 0 < c3 + hp)
    ∧ (c3 + hm = -eps ∧ c3 + hm < 0) := by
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
