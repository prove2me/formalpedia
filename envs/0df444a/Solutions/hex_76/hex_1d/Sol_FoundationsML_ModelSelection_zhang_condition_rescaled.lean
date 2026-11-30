-- Prove2me | solution 1 for FoundationsML.ModelSelection.zhang_condition_rescaled
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:49:03.200877+00:00
-- url     : https://prove2.me/submissions/5ec53a7c-848c-4a82-95c8-b9a5ff67e67e

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

open FoundationsML.ModelSelection in
theorem solution {X : Type*} (η : X → ℝ) (Φ : ℝ → ℝ) (hΦ : X → ℝ) (s c : ℝ)
    (hc : 0 < c) (x : X)
    (hassm : |BayesScore η x| ^ s ≤
      c ^ s * (PhiLossPointwise η Φ x 0 - PhiLossPointwise η Φ x (hΦ x))) :
    |2 * η x - 1| ^ s ≤ (2 * c) ^ s * (Φ 0 - PhiLossPointwise η Φ x (hΦ x)) := by
  have hL0 : PhiLossPointwise η Φ x 0 = Φ 0 := by
    simp only [PhiLossPointwise, neg_zero]; ring
  rw [hL0] at hassm
  have e : |2 * η x - 1| = 2 * |BayesScore η x| := by
    rw [BayesScore, show 2 * η x - 1 = 2 * (η x - 1 / 2) by ring, abs_mul, abs_two]
  rw [e, Real.mul_rpow (by norm_num) (abs_nonneg _), Real.mul_rpow (by norm_num) hc.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left hassm (Real.rpow_nonneg (by norm_num) _)
