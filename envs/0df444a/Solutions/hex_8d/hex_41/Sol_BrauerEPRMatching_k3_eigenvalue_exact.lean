-- Prove2me | solution 1 for BrauerEPRMatching.k3_eigenvalue_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:53:49.611948+00:00
-- url     : https://prove2.me/submissions/d8685180-5807-4664-b571-db500215cc2c

import Mathlib
set_option autoImplicit false

theorem solution (d : Int) :
    (2 * 1 + 1) * (2 * 1 + d - 1) - (d - 1) = 2 * (d + 2) := by
  ring
