-- Prove2me | solution 1 for BrauerEPRMatching.c4_eigenvalue_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:53:58.523511+00:00
-- url     : https://prove2.me/submissions/dc1a0278-56dd-4d1a-8d14-be8c554f22eb

import Mathlib
set_option autoImplicit false

theorem solution (d : Int) :
    2 * (d + (2 - 2) + (2 - 1)) = 4 + (d - 1) * 2 := by
  ring
