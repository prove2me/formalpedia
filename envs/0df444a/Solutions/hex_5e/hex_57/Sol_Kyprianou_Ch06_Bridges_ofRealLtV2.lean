-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ofRealLtV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T08:27:50.526907+00:00
-- url     : https://prove2.me/submissions/1f0232a1-b526-4641-9356-bed57372fd10

import Mathlib
set_option autoImplicit false
theorem solution (a b : Real) (ha : 0 ≤ a) (h : a < b) : ENNReal.ofReal a < ENNReal.ofReal b := by
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha).mpr h
