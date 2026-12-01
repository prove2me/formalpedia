-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftSubAddCancelHypV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:31:46.391809+00:00
-- url     : https://prove2.me/submissions/2d2876d9-c6af-489a-a897-ee488d454122

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b : NNReal) (h : b ≤ a) : a - b + b = a := by
  exact tsub_add_cancel_of_le h
