-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectSubsetBothV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:24:28.330873+00:00
-- url     : https://prove2.me/submissions/f5a08254-cd0b-4d34-af80-d6bde3559bcf

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem solution
    (L1 L2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    L1 ⊆ L2 → m1 ⊆ m2 →
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1} ⊆ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2}) := by
  intro hL hm a ha
  simp only [Set.mem_setOf_eq] at ha ⊢
  exact ⟨hL ha.1, hm ha.2⟩
