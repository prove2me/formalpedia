-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.withTopCoeLtCoeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:25:06.72836+00:00
-- url     : https://prove2.me/submissions/e9e4ae27-3846-4562-8a1b-2f56e87d9af9

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b : NNReal) (h : a < b) : (a : WithTop NNReal) < (b : WithTop NNReal) := by
  exact_mod_cast h
