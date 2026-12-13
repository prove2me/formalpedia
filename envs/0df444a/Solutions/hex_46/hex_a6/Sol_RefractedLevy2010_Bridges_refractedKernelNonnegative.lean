-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractedKernelNonnegative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:47:13.110344+00:00
-- url     : https://prove2.me/submissions/df94a80b-0790-4192-9865-591c262f571a

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Classical
noncomputable section

theorem solution (W V : ℝ → ℝ) (δ b x y : ℝ)
    (hδ : 0 ≤ δ) (hWm : Monotone W) (hW : ∀ z, 0 ≤ W z)
    (hV : ∀ z, 0 ≤ V z) (hV0 : ∀ z < 0, V z = 0) :
    0 ≤ kernel W V δ b x y := by
  by_cases hby : b ≤ y
  · rw [kernel,if_pos hby]
    exact hV _
  rw [kernel,if_neg hby,w]
  apply add_nonneg (hW _) (mul_nonneg hδ _)
  by_cases hx : b ≤ x
  · exact intervalIntegral.integral_nonneg hx (fun s _ => mul_nonneg (hV _) hWm.deriv_nonneg)
  · rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le (le_of_not_ge hx)]
    have hI : ∀ z ∈ Ioc x b, V (x-z)*deriv W (z-y) = 0 := fun z hz => by
      rw [hV0 _ (sub_neg.mpr hz.1),zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ioc hI,integral_zero,neg_zero]
