-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.markRectUnivLabelsV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:45:48.97754+00:00
-- url     : https://prove2.me/submissions/33d08d16-0bdf-4211-8057-804a7bded51c

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section
theorem solution
    (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ (Set.univ : Set NNReal) ∧ a.2 ∈ m} = Set.univ ×ˢ m := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Set.univ; first | rfl | ring | abel | norm_num | simp_all | grind)
