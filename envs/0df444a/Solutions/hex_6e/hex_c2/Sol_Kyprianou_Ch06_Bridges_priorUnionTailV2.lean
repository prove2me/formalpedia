-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorUnionTailV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:21:43.950507+00:00
-- url     : https://prove2.me/submissions/c143b70b-26a3-49e9-a1b6-e610654f63d2

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
set_option autoImplicit false
open scoped NNReal
open Kyprianou.Ch06
theorem solution (s : NNReal) : {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × Kyprianou.Ch06.ExcursionMarkV2 | s < a.1} = Set.univ := by
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact Or.comm.mp (lt_or_ge s x.1)
