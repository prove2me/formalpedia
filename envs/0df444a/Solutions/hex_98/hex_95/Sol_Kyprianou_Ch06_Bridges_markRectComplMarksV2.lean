-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectComplMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:12:09.795245+00:00
-- url     : https://prove2.me/submissions/90f8adb8-5b4a-4b17-9337-55a31e846946

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (L : Set NNReal) (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∉ m} =
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L} \
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m} := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
  constructor
  · rintro ⟨hmem, hnmem⟩
    refine ⟨hmem, ?_⟩
    intro hcon
    exact hnmem hcon.2
  · rintro ⟨hmem, hcon⟩
    refine ⟨hmem, ?_⟩
    intro hmem2
    exact hcon ⟨hmem, hmem2⟩
