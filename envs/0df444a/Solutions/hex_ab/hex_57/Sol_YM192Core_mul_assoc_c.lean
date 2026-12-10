-- Prove2me | solution 1 for YM192Core.mul_assoc_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:41:37.992025+00:00
-- url     : https://prove2.me/submissions/83e15003-b2cf-40f0-98f3-b770cb23eb21

import Mathlib

theorem solution (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c) := by intro c; ring
