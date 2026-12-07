-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.markRectUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:30:43.753712+00:00
-- url     : https://prove2.me/submissions/965c7483-8003-49b8-ad10-156090bc23b0

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section
theorem solution :
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ (Set.univ : Set NNReal) ∧ a.2 ∈ (Set.univ : Set ExcursionMarkV2)} = Set.univ) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
