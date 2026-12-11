-- Prove2me | solution 1 for YM190.mul_prod_expand
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:48:30.694212+00:00
-- url     : https://prove2.me/submissions/59f6dcd7-7140-4c84-a865-e3bedcf2dc28

import Mathlib

theorem solution (a b c d x y : Nat) :
    (a * x + b * y) * (c * x + d * y) =
      (a * c) * (x * x) + (a * d + b * c) * (x * y) + (b * d) * (y * y) := by ring
