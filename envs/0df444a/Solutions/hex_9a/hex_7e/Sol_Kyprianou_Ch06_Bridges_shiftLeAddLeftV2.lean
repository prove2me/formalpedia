-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLeAddLeftV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:39:31.421441+00:00
-- url     : https://prove2.me/submissions/d3a09c6f-0c65-421c-9f71-c7cf1a69ab4a

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c : NNReal) (h : a ≤ b) : c + a ≤ c + b := by
  gcongr
