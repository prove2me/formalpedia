-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftZeroAddLtV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T03:44:05.44766+00:00
-- url     : https://prove2.me/submissions/0bb7ff5c-92a7-46cd-9f64-85329cf82849

import Mathlib
set_option autoImplicit false
open scoped NNReal

theorem solution (a b : NNReal) (h : a < b) : 0 + a < 0 + b := by
  simpa using h
