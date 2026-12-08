-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.markRectEmptyLabelsV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:54:30.534939+00:00
-- url     : https://prove2.me/submissions/a6676490-dd7a-4b05-a308-ab950154785a

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution
    (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ (∅ : Set NNReal) ∧ a.2 ∈ m} = ∅ := by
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
