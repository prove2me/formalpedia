-- Prove2me | solution 1 for YM190.mul_comm_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:46:26.472946+00:00
-- url     : https://prove2.me/submissions/d2c809b6-dd5c-494d-b743-7b539f76dad0

import Mathlib

theorem solution (a b : Nat) : a * b = b * a := Nat.mul_comm a b
