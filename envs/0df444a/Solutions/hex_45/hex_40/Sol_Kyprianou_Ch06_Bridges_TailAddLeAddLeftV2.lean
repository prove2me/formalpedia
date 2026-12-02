-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.TailAddLeAddLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:18:19.877096+00:00
-- url     : https://prove2.me/submissions/0946e894-01b4-43c7-97f3-7ea7df77afb1

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (a b s : NNReal) (h : a ≤ b) : s + a ≤ s + b := by
  gcongr
