-- Prove2me | solution 1 for Noba2021.Bridges.barrierGapAcrossLeg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:52:55.396054+00:00
-- url     : https://prove2.me/submissions/be69b7e6-57d6-4509-bb4c-3ec6dc9f743b

import Mathlib
open MeasureTheory ProbabilityTheory Filter Set
set_option autoImplicit false

theorem solution (ε g m : ℝ) (hg : g ∈ Icc 0 ε) :
    let l := max 0 m - max 0 (m-(ε-g))
    let r := max 0 m - max 0 (m-g)
    g+l ∈ Icc g ε ∧ g-r ∈ Icc 0 g ∧
    (ε ≤ m → g+l = ε ∧ g-r = 0) := by
  obtain ⟨h0, h1⟩ := hg
  intro l r
  simp only [l, r, mem_Icc]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun hm => ⟨?_, ?_⟩⟩ <;>
  · rcases le_total 0 m with h | h <;>
    rcases le_total 0 (m-(ε-g)) with h' | h' <;>
    rcases le_total 0 (m-g) with h'' | h'' <;>
    simp [max_eq_left, max_eq_right, h, h', h''] <;> linarith
