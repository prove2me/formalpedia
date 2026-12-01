-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftSubAddRestoreV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:52:19.329241+00:00
-- url     : https://prove2.me/submissions/ec2da289-f6d5-4c1f-8606-9b13671a50c4

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (s a : NNReal) (h : s ≤ a) : (a - s) + s = a := by
  exact tsub_add_cancel_of_le h
