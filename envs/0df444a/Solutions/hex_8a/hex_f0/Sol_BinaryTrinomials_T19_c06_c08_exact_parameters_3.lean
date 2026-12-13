-- Prove2me | solution 3 for BinaryTrinomials.T19_c06_c08_exact_parameters
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:53.745575+00:00
-- url     : https://prove2.me/submissions/8e3a9afe-8f50-4a54-ac30-219fe3eda60d

import Mathlib
import Definitions.hex_47.hex_91.Def_BinaryTrinomialsCert_8PBBTY

open BinaryTrinomials
theorem solution :
    m_deg 6 = 1366 ∧ M_mod 6 = 4099 ∧
    m_deg 8 = 21846 ∧ M_mod 8 = 65539 ∧
    m_deg 9 = 87382 ∧ M_mod 9 = 262147 := by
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
