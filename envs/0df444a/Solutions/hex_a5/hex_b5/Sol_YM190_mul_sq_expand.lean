-- Prove2me | solution 1 for YM190.mul_sq_expand
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:48:31.474137+00:00
-- url     : https://prove2.me/submissions/5f260e0a-dfb1-4451-bfa8-6c426a8e0902

import Mathlib

theorem solution (a b x y : Nat) :
    (a * x + b * y) * (a * x + b * y) =
      (a * a) * (x * x) + (2 * a * b) * (x * y) + (b * b) * (y * y) := by ring
