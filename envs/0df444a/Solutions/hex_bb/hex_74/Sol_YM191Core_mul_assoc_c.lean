-- Prove2me | solution 1 for YM191Core.mul_assoc_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:30:47.13277+00:00
-- url     : https://prove2.me/submissions/4ad6d0a5-cc63-428b-9fd7-46c41c2c9ed6

import Mathlib

theorem solution (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c) := by
  intro c; exact Nat.mul_assoc a b c
