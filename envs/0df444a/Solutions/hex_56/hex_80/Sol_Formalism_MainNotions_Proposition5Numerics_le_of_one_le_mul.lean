-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.le_of_one_le_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:20:11.411729+00:00
-- url     : https://prove2.me/submissions/602e2372-39ae-4292-a327-06a6e3c5b8b9

import Mathlib
set_option autoImplicit false

theorem solution (l d t : ℝ) (hl : 1 ≤ l) (hd : 0 ≤ d) (h : l * d ≤ t) : d ≤ t := by
  nlinarith
