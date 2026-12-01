-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.sqNonnegRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:02:00.027159+00:00
-- url     : https://prove2.me/submissions/fc2520b6-213a-469d-b6de-4b2e1e665a9e

import Mathlib
set_option autoImplicit false
theorem solution
    (a : Real) : 0 ≤ a ^ 2 := by
  exact sq_nonneg a
