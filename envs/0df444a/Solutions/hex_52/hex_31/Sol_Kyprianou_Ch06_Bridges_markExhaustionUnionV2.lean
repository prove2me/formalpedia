-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markExhaustionUnionV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:37:42.166138+00:00
-- url     : https://prove2.me/submissions/84bf1dd8-05a9-4650-a101-41f51baa43a6

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution :
    (⋃ n : Nat, {a : NNReal × ExcursionMarkV2 | a.1 ≤ n}) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro a
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  obtain ⟨n, hn⟩ := exists_nat_ge a.1
  exact ⟨n, hn⟩
