-- Prove2me | solution 1 for YM190.mul_assoc_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:48:34.028625+00:00
-- url     : https://prove2.me/submissions/e067f8b5-927f-457c-a7df-f56041c36e64

import Mathlib

theorem solution (a b c : Nat) : (a * b) * c = a * (b * c) := Nat.mul_assoc a b c
