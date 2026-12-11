-- Prove2me | solution 2 for GlobalRatioMonotonicity.global_relay_seam_coverage
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:40:15.05295+00:00
-- url     : https://prove2.me/submissions/b3cb222e-bce2-457e-b6fe-d41f4f0c1168

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem solution (beta : Rat) (hb : 0 < beta) :
    (0 < beta ∧ beta ≤ 1 / 20) ∨
    (1 / 20 ≤ beta ∧ beta ≤ 3) ∨
    (3 ≤ beta ∧ beta ≤ 6) ∨
    (6 ≤ beta ∧ beta ≤ 15) ∨
    (15 ≤ beta ∧ beta ≤ 20) ∨
    (20 ≤ beta ∧ beta ≤ 1000 / 9) ∨
    (1000 / 9 ≤ beta) := by
  by_cases h1 : beta ≤ 1 / 20
  · exact Or.inl ⟨hb, h1⟩
  · by_cases h2 : beta ≤ 3
    · exact Or.inr (Or.inl ⟨by grind, h2⟩)
    · by_cases h3 : beta ≤ 6
      · exact Or.inr (Or.inr (Or.inl ⟨by grind, h3⟩))
      · by_cases h4 : beta ≤ 15
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by grind, h4⟩)))
        · by_cases h5 : beta ≤ 20
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by grind, h5⟩))))
          · by_cases h6 : beta ≤ 1000 / 9
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by grind, h6⟩)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by grind))))))
