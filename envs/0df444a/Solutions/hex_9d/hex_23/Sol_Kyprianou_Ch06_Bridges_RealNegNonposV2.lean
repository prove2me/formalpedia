-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.RealNegNonposV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T14:09:41.030154+00:00
-- url     : https://prove2.me/submissions/68bf0ece-3bc8-4b71-bd42-92568466f307

import Mathlib.Data.Real.Basic
set_option autoImplicit false

theorem solution (x : Real) (hx : 0 <= x) : -x <= 0 := by
  exact neg_nonpos.mpr hx
