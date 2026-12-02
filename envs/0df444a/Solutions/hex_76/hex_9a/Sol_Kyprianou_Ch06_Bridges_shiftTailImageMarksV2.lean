-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftTailImageMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:33:18.642573+00:00
-- url     : https://prove2.me/submissions/f2b8f6f8-e101-49fc-8e7d-d92a33501f5d

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (s : NNReal) :
    (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) '' {a : NNReal × ExcursionMarkV2 | s < a.1} = {b : NNReal × ExcursionMarkV2 | 0 < b.1} := by
  ext b
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact tsub_pos_of_lt ha
  · intro hb
    refine ⟨(b.1 + s, b.2), ?_, ?_⟩
    · show s < (b.1 + s)
      exact lt_add_of_pos_left s hb
    · simp only [add_tsub_cancel_right]
