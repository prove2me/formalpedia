-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailShiftAddCancelV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:47:56.581921+00:00
-- url     : https://prove2.me/submissions/3bb95e2e-1278-4b64-9e0b-0569b5942dc8

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (s a : NNReal) (h : s <= a) : (a - s) + s = a := by
  exact tsub_add_cancel_of_le h
