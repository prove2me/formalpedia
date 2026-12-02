-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailShiftImagePosMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:04:54.621166+00:00
-- url     : https://prove2.me/submissions/14c73db7-9783-4369-a904-952da6006559

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (s : NNReal) :
    (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) '' {a | s < a.1} ⊆
    {b : NNReal × ExcursionMarkV2 | 0 < b.1} := by
  rintro b ⟨a, ha, rfl⟩
  simp only [Set.mem_ofPred_eq] at ha ⊢
  exact tsub_pos_of_lt ha
