-- Prove2me | solution 2 for AvramDividend.Classical.avram_gbB314_gaussian_density_inverse_volatility_product
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:11:53.121481+00:00
-- url     : https://prove2.me/submissions/ebf0b7f4-b8fc-4d92-93ca-ebd8f4f106ec

import Mathlib
open scoped NNReal ENNReal
noncomputable section
theorem solution (sigma y : ℝ) :
    (Real.sqrt (2 * Real.pi))⁻¹ * sigma⁻¹ * y =
      (1 / (sigma * Real.sqrt (2 * Real.pi))) * y := by
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | simp
  | simp_all
  | omega
  | linarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
