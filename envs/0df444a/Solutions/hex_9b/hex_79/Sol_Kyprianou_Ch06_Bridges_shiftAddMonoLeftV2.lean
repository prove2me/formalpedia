-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftAddMonoLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:16:41.315202+00:00
-- url     : https://prove2.me/submissions/5bdc4bed-d626-4582-a674-d9b6117cf6b3

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c : NNReal) (h : a ≤ b) : c + a ≤ c + b := by
  gcongr
