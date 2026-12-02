-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectUnionBothV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:38:27.243176+00:00
-- url     : https://prove2.me/submissions/1213b11b-d07e-4901-8ed7-88c9a6793fe9

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem solution
    (L1 L2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∪ L2 ∧ a.2 ∈ m1 ∪ m2} = {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m2} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2}) := by
  ext a
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hL, hM⟩
    cases hL with
    | inl hL1 =>
      cases hM with
      | inl hM1 => exact Or.inl (Or.inl (Or.inl ⟨hL1, hM1⟩))
      | inr hM2 => exact Or.inl (Or.inl (Or.inr ⟨hL1, hM2⟩))
    | inr hL2 =>
      cases hM with
      | inl hM1 => exact Or.inl (Or.inr ⟨hL2, hM1⟩)
      | inr hM2 => exact Or.inr ⟨hL2, hM2⟩
  · rintro (((⟨hL1, hM1⟩ | ⟨hL1, hM2⟩) | ⟨hL2, hM1⟩) | ⟨hL2, hM2⟩)
    · exact ⟨Or.inl hL1, Or.inl hM1⟩
    · exact ⟨Or.inl hL1, Or.inr hM2⟩
    · exact ⟨Or.inr hL2, Or.inl hM1⟩
    · exact ⟨Or.inr hL2, Or.inr hM2⟩
