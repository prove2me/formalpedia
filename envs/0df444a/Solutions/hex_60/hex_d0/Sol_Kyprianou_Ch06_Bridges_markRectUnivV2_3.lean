-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.markRectUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:45:51.361734+00:00
-- url     : https://prove2.me/submissions/fbbe2f8a-36f1-4dd1-b036-51e468cdf80b

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section
theorem solution :
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ (Set.univ : Set NNReal) ∧ a.2 ∈ (Set.univ : Set ExcursionMarkV2)} = Set.univ) := by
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
  | (try unfold ExcursionMarkV2; try unfold Set.univ; first | rfl | ring | abel | norm_num | simp_all | grind)
