-- Prove2me | solution 1 for BrauerEPRMatching.k3_cubic_factor_epr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T05:53:05.434809+00:00
-- url     : https://prove2.me/submissions/9d7a5ec4-e562-4155-a71c-a75e31c639d0

import Mathlib
set_option autoImplicit false

theorem solution (x : Int) :
    x * x * x - 3 * x - 2 = (x - 2) * ((x + 1) * (x + 1)) := by
  ring
