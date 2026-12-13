-- Prove2me | solution 2 for CubicP3Partition.R03SP01ThreeOneArbitraryPortsArithmetic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T11:04:06.526539+00:00
-- url     : https://prove2.me/submissions/90b40d59-e9a1-43c6-afe3-9b48eb6b80d9

import Mathlib
theorem solution
    (b d : Nat) (hb : 1 ≤ b) (hd : 1 ≤ d) (hdn : d < 1 + 3 * b) :
    (d % 3 = 0 ∧ 3 ∣ d - 3 ∧ 3 ∣ (1 + 3 * b) - d - 1) ∨
    (d % 3 = 1 ∧ 3 ∣ d - 1 ∧ 3 ∣ (1 + 3 * b) - d - 3) ∨
    (d % 3 = 2 ∧ 3 ∣ d - 2 ∧ 3 ∣ (1 + 3 * b) - d - 2) := by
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
  | simp
  | simp_all
  | grind
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (ext; simp_all)
  | fun_prop
  | aesop
