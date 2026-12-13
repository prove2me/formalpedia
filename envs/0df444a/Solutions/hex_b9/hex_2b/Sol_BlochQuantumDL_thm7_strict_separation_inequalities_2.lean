-- Prove2me | solution 2 for BlochQuantumDL.thm7_strict_separation_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:41:49.03026+00:00
-- url     : https://prove2.me/submissions/18cfd245-df91-4d7f-adf1-3393e7f9bedf

import Mathlib
import Definitions.hex_08.hex_31.Def_BlochQuantumDistanceLaplacianCore_8BTSYM

open BlochQuantumDL BlochQuantumDL.ZS6 BlochQuantumDL.ZQ6 BlochQuantumDL.ZG
theorem solution :
    (1 < 3 ∧ 2 < 4) ∧
    (5 < 6 ∧ 4 < 5) ∧
    (1 < 2 ∧ 5 < 6) ∧
    (3 < 4 ∧ 4 < 8) := by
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
