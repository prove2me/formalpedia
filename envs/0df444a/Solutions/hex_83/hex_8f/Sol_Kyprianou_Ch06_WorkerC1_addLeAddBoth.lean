-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.addLeAddBoth
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:34:45.023506+00:00
-- url     : https://prove2.me/submissions/226c3f31-77bc-4928-a77e-87884508d5cb

import Mathlib
set_option autoImplicit false
theorem solution (a b c d : Real) (hab : a ≤ b) (hcd : c ≤ d) :
    a + c ≤ b + d :=
  add_le_add hab hcd
