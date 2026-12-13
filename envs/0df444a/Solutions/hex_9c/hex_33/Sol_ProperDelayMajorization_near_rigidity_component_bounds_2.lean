-- Prove2me | solution 2 for ProperDelayMajorization.near_rigidity_component_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:02.074487+00:00
-- url     : https://prove2.me/submissions/3a4275cf-b45e-4b92-9b5b-292d3cc230ea

import Mathlib
import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2
theorem solution
    {leadSum botSum twoNu twoBeta eps : Int}
    (hbot : 0 ≤ botSum)
    (hdelta : 0 ≤ (leadSum - botSum) - twoNu)
    (hdetour : 0 ≤ twoNu - twoBeta)
    (hsurplus : leadSum - twoBeta ≤ eps) :
    botSum ≤ eps ∧ ((leadSum - botSum) - twoNu) ≤ eps ∧ (twoNu - twoBeta) ≤ eps := by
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
