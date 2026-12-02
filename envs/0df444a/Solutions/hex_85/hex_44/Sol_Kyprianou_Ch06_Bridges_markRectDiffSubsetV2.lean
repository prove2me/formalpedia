-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectDiffSubsetV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:32:47.403956+00:00
-- url     : https://prove2.me/submissions/6a83f142-2878-437a-84c7-8268daf7376f

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem solution
    (L1 L2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2} ⊆ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∪ L2 ∧ a.2 ∈ m1 ∪ m2}) := by
  intro a ha
  simp only [Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_union] at ha ⊢
  exact ⟨Or.inl ha.1.1, Or.inl ha.1.2⟩
