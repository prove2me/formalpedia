-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.markRectUnivMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:45:51.425563+00:00
-- url     : https://prove2.me/submissions/33391f8f-389c-420b-91b8-3601501b161a

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section
theorem solution
    (s : Set NNReal) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ s ∧ a.2 ∈ (Set.univ : Set ExcursionMarkV2)} = s ×ˢ Set.univ := by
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
