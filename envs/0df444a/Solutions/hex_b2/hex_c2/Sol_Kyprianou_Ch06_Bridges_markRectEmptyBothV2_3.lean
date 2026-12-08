-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.markRectEmptyBothV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:55:00.670061+00:00
-- url     : https://prove2.me/submissions/2536b1cb-a04c-40cc-8e44-6ae7b1d59e01

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section
theorem solution :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ (∅ : Set NNReal) ∧ a.2 ∈ (∅ : Set ExcursionMarkV2)} = ∅ := by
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
  | (try unfold ExcursionMarkV2; first | rfl | ring | abel | norm_num | simp_all | grind)
