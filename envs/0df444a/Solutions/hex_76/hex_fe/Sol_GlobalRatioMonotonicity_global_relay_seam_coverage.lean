-- Prove2me | solution 1 for GlobalRatioMonotonicity.global_relay_seam_coverage
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T19:38:51.081425+00:00
-- url     : https://prove2.me/submissions/13e03fcc-73dd-4ca2-85e6-27c51694a60f

import Mathlib.Tactic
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
  rcases le_total beta (1/20) with h|h
  · exact Or.inl ⟨hb, h⟩
  rcases le_total beta 3 with h2|h2
  · exact Or.inr (Or.inl ⟨h, h2⟩)
  rcases le_total beta 6 with h3|h3
  · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
  rcases le_total beta 15 with h4|h4
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4⟩)))
  rcases le_total beta 20 with h5|h5
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, h5⟩))))
  rcases le_total beta (1000/9) with h6|h6
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, h6⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6)))))
