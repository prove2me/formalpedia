-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftLtOfLtOfLeV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:23:15.398737+00:00
-- url     : https://prove2.me/submissions/2f0110e4-75bc-42e0-a05b-090a2d1aea73

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b c : NNReal) (hab : a < b) (hbc : b ≤ c) : a < c := by
  exact lt_of_lt_of_le hab hbc
