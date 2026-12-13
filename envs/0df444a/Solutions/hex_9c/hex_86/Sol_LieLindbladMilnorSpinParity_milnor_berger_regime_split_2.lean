-- Prove2me | solution 2 for LieLindbladMilnorSpinParity.milnor_berger_regime_split
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:45.801028+00:00
-- url     : https://prove2.me/submissions/de69e58e-ca49-48a9-815b-4272d9cd6637

import Mathlib
import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity
theorem solution (two_lam : Int) (hpos : 0 < two_lam) :
    (0 < two_lam - 1 ↔ 1 < two_lam) ∧
    (two_lam - 1 = 1 ↔ two_lam = 2) ∧
    (1 < two_lam - 1 ↔ 2 < two_lam) := by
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
