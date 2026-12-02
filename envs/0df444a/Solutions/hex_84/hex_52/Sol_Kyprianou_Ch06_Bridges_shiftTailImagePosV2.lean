-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftTailImagePosV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:28:03.560495+00:00
-- url     : https://prove2.me/submissions/cdba531a-2826-46f4-86bc-27e8e21ef2b9

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem solution (s : NNReal) :
    (fun a : NNReal × Nat => (a.1 - s, a.2)) '' {a : NNReal × Nat | s < a.1} = {b : NNReal × Nat | 0 < b.1} := by
  ext b
  simp only [Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact tsub_pos_of_lt ha
  · intro hb
    refine ⟨(b.1 + s, b.2), ?_, ?_⟩
    · show s < (b.1 + s)
      exact lt_add_of_pos_left s hb
    · simp only [add_tsub_cancel_right]
