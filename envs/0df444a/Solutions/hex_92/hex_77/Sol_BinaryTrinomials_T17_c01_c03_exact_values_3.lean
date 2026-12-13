-- Prove2me | solution 3 for BinaryTrinomials.T17_c01_c03_exact_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:52.639795+00:00
-- url     : https://prove2.me/submissions/5e3ed088-f685-4da4-bed4-db94eba045e7

import Mathlib
import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials
theorem solution :
    m_deg 1 = 2 ∧ M_mod 1 = 7 ∧ Nat.lcm 3 6 = 6 ∧
    m_deg 2 = 6 ∧ M_mod 2 = 19 ∧
    m_deg 3 = 22 ∧ M_mod 3 = 67 := by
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
