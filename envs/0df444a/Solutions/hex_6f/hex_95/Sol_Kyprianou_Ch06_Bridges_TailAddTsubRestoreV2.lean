-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailAddTsubRestoreV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:09:34.047146+00:00
-- url     : https://prove2.me/submissions/a8d2b240-1fb7-4875-9912-f5db21342113

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (a s : NNReal) : a + s - s = a := by
  simp
