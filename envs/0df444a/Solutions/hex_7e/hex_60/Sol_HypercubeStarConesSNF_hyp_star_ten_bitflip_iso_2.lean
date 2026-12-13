-- Prove2me | solution 2 for HypercubeStarConesSNF.hyp_star_ten_bitflip_iso
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:37.163239+00:00
-- url     : https://prove2.me/submissions/b6f8be06-1183-41c6-8616-0b4e17eb3dcf

import Mathlib
theorem solution (w c : Nat) :
    (w + 1 + c) % 2 ≠ (w + c) % 2 ∧ (w + 1) % 2 ≠ w % 2 := by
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
