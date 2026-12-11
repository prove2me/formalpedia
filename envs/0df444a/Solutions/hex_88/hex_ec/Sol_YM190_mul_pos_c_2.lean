-- Prove2me | solution 2 for YM190.mul_pos_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:53:49.276801+00:00
-- url     : https://prove2.me/submissions/414e3061-7d5c-4a28-9723-dd01fc8189fc

import Mathlib

theorem solution {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := Nat.mul_pos ha hb
