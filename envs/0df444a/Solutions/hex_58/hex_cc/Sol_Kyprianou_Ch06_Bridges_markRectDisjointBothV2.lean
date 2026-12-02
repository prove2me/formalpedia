-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectDisjointBothV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:57:14.797358+00:00
-- url     : https://prove2.me/submissions/814fa9ba-7d8c-43b4-a143-4bf4e90ac559

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem solution
    (s1 s2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2)
    (hL : Disjoint s1 s2) (hM : Disjoint m1 m2) :
    Disjoint {a : NNReal × ExcursionMarkV2 | a.1 ∈ s1 ∧ a.2 ∈ m1} {a : NNReal × ExcursionMarkV2 | a.1 ∈ s2 ∧ a.2 ∈ m2} := by
  have _hm := hM
  rw [Set.disjoint_left]
  intro a ha hb
  simp only [Set.mem_ofPred_eq] at ha hb
  obtain ⟨h1, _⟩ := ha
  obtain ⟨h2, _⟩ := hb
  exact Set.disjoint_left.mp hL h1 h2
