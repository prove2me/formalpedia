-- Prove2me | solution 1 for YM191Core.left_distrib_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:31:20.408318+00:00
-- url     : https://prove2.me/submissions/5a00861d-36c3-4b32-81ff-a47bf60daca7

import Mathlib

theorem solution (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c := by
  intro c; exact Nat.left_distrib a b c
