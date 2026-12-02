-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectInterBothV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:47:56.973396+00:00
-- url     : https://prove2.me/submissions/c7933324-b071-43bf-a362-79157d53e061

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section
theorem solution
    (L1 L2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1} ∩ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2} = {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∩ L2 ∧ a.2 ∈ m1 ∩ m2}) := by
  ext a
  simp only [mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hL1, hM1⟩, ⟨hL2, hM2⟩⟩
    exact ⟨⟨hL1, hL2⟩, ⟨hM1, hM2⟩⟩
  · rintro ⟨⟨hL1, hL2⟩, ⟨hM1, hM2⟩⟩
    exact ⟨⟨hL1, hM1⟩, ⟨hL2, hM2⟩⟩
