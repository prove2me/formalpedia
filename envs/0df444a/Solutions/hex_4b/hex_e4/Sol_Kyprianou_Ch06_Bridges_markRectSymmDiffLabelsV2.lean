-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectSymmDiffLabelsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:16:48.951151+00:00
-- url     : https://prove2.me/submissions/d0b9f6d7-355c-4d19-b6bb-33a58a3dc315

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (L1 L2 : Set NNReal) (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ (L1 \ L2) ∪ (L2 \ L1) ∧ a.2 ∈ m} =
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m}) ∪
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m}) := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_union]
  constructor
  · rintro ⟨hU, hm⟩
    cases hU with
    | inl h12 =>
      exact Or.inl ⟨⟨h12.1, hm⟩, fun hcon => h12.2 hcon.1⟩
    | inr h21 =>
      exact Or.inr ⟨⟨h21.1, hm⟩, fun hcon => h21.2 hcon.1⟩
  · rintro (⟨⟨h1, hm⟩, hcon⟩ | ⟨⟨h2, hm⟩, hcon⟩)
    · exact ⟨Or.inl ⟨h1, fun h2 => hcon ⟨h2, hm⟩⟩, hm⟩
    · exact ⟨Or.inr ⟨h2, fun h1 => hcon ⟨h1, hm⟩⟩, hm⟩
