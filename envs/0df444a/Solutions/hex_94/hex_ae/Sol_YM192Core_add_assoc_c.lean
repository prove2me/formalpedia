-- Prove2me | solution 1 for YM192Core.add_assoc_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:39:37.33623+00:00
-- url     : https://prove2.me/submissions/d70f84c1-de62-4660-88a4-4b10abcc5ecf

theorem solution (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c) := by
  intro c; exact Nat.add_assoc a b c
