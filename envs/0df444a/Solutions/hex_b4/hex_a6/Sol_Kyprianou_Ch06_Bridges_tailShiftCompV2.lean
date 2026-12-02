-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailShiftCompV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T11:03:03.101164+00:00
-- url     : https://prove2.me/submissions/64d949b3-1200-46c6-99ee-895738d7933f

import Mathlib.Data.NNReal.Defs
open scoped NNReal

theorem solution (a s t : NNReal) : (a - s) - t = a - (s + t) := by
  exact tsub_tsub a s t
