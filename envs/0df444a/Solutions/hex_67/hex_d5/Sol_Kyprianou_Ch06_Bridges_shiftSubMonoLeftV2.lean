-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftSubMonoLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:58:09.559897+00:00
-- url     : https://prove2.me/submissions/068222ec-db92-4ade-b26c-ffbb1f60802f

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b s : NNReal) (h : a ≤ b) : s - b ≤ s - a := by
  exact tsub_le_tsub_left h s
