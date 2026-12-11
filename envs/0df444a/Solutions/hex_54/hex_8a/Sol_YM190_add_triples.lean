-- Prove2me | solution 1 for YM190.add_triples
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:48:29.851855+00:00
-- url     : https://prove2.me/submissions/ccbafe27-be82-43ec-a7b4-dbbf4fbb4fe5

import Mathlib

theorem solution (a1 b1 c1 a2 b2 c2 x y z : Nat) :
    (a1 * x + b1 * y + c1 * z) + (a2 * x + b2 * y + c2 * z) =
      (a1 + a2) * x + (b1 + b2) * y + (c1 + c2) * z := by ring
