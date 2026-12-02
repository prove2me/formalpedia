-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.RealMulNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T14:03:29.152791+00:00
-- url     : https://prove2.me/submissions/5999c6d6-7217-41b6-8c29-25d258d3364b

import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem solution (a b : Real) (ha : 0 <= a) (hb : 0 <= b) : 0 <= a * b := by
  exact mul_nonneg ha hb
