-- Prove2me | solution 1 for FoundationsML.ModelSelection.prob_sum_gt_le_split
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:00:14.163141+00:00
-- url     : https://prove2.me/submissions/29ca651b-fed9-4e3f-bfd5-9e99d9f79e1c

import Mathlib

open MeasureTheory

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X₁ X₂ : Ω → ℝ) (ε : ℝ) :
    μ {ω | ε < X₁ ω + X₂ ω} ≤ μ {ω | ε / 2 < X₁ ω} + μ {ω | ε / 2 < X₂ ω} := by
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hω
  simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
  by_contra hc
  push_neg at hc
  linarith [hc.1, hc.2]
