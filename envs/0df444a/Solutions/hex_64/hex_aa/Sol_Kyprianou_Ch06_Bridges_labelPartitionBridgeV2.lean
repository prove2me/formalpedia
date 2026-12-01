-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.labelPartitionBridgeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:27:49.651099+00:00
-- url     : https://prove2.me/submissions/3a45458a-1b6d-4b2f-9897-9dc6985a5564

import Mathlib
import Theorems.hex_7b.hex_ee.Thm_Kyprianou_Ch06_Bridges_labelLtComplementV2
import Theorems.hex_b5.hex_49.Thm_Kyprianou_Ch06_Bridges_labelLeLtUnionV2
import Theorems.hex_61.hex_18.Thm_Kyprianou_Ch06_Bridges_labelPosLeDisjointV2
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem solution
    {E : Type} (s : NNReal) : ({a : NNReal × E | s < a.1} = {a : NNReal × E | a.1 ≤ s}ᶜ) ∧
    ({a : NNReal × E | a.1 ≤ s} ∪ {a : NNReal × E | s < a.1} = Set.univ) ∧
    Disjoint ({a : NNReal × E | 0 < a.1} : Set (NNReal × E)) {a : NNReal × E | a.1 ≤ 0} := by
  exact ⟨Kyprianou.Ch06.Bridges.labelLtComplementV2 s,
    Kyprianou.Ch06.Bridges.labelLeLtUnionV2 s,
    Kyprianou.Ch06.Bridges.labelPosLeDisjointV2⟩
