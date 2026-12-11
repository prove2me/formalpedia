-- Prove2me | solution 2 for GlobalRatioMonotonicity.lambda_lane_coverage
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:40:31.667505+00:00
-- url     : https://prove2.me/submissions/de415131-9197-46aa-8af4-a3b539b95f1f

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (lam : Rat) (hlam : 0 < lam) :
    (0 < lam ∧ lam ≤ 3 / 2) ∨
    (3 / 2 ≤ lam ∧ lam ≤ 2) ∨
    (2 ≤ lam ∧ lam ≤ 3) ∨
    (3 ≤ lam) := by
  by_cases h1 : lam ≤ 3 / 2
  · exact Or.inl ⟨hlam, h1⟩
  · by_cases h2 : lam ≤ 2
    · exact Or.inr (Or.inl ⟨by grind, h2⟩)
    · by_cases h3 : lam ≤ 3
      · exact Or.inr (Or.inr (Or.inl ⟨by grind, h3⟩))
      · exact Or.inr (Or.inr (Or.inr (by grind)))
