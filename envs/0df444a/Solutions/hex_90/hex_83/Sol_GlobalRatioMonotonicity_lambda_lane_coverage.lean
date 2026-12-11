-- Prove2me | solution 1 for GlobalRatioMonotonicity.lambda_lane_coverage
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:34:10.988035+00:00
-- url     : https://prove2.me/submissions/ceb04b81-eda0-468a-a7ec-c9f0f38762d7

import Mathlib
import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (lam : Rat) (hlam : 0 < lam) :
    (0 < lam ∧ lam ≤ 3 / 2) ∨
    (3 / 2 ≤ lam ∧ lam ≤ 2) ∨
    (2 ≤ lam ∧ lam ≤ 3) ∨
    (3 ≤ lam) := by
  by_cases h1 : lam ≤ 3/2
  · exact Or.inl ⟨hlam, h1⟩
  by_cases h2 : lam ≤ 2
  · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
  by_cases h3 : lam ≤ 3
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith, h3⟩))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))
