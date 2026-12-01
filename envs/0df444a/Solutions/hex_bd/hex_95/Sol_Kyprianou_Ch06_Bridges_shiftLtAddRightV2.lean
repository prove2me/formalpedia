-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLtAddRightV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:31:05.24655+00:00
-- url     : https://prove2.me/submissions/324f277b-b379-405c-be21-b5c10a5ce9c4

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c : NNReal) (h : a < b) : a + c < b + c := by
  gcongr
