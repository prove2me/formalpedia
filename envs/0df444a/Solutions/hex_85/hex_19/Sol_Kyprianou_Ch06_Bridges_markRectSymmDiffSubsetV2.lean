-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectSymmDiffSubsetV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:35:46.975944+00:00
-- url     : https://prove2.me/submissions/94fcb563-526a-4f5e-a0df-0cb1463e7619

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem solution
    (L1 L2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    (({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2}) ∪ ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1}) ⊆ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∪ L2 ∧ a.2 ∈ m1 ∪ m2}) := by
  intro a ha
  simp only [Set.mem_union, Set.mem_sdiff, Set.mem_ofPred_eq] at ha ⊢
  cases ha with
  | inl h => exact ⟨Or.inl h.1.1, Or.inl h.1.2⟩
  | inr h => exact ⟨Or.inr h.1.1, Or.inr h.1.2⟩
