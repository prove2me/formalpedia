-- Prove2me | solution 1 for YM192Core.add_comm_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:39:54.258725+00:00
-- url     : https://prove2.me/submissions/13ba1029-eae4-4efa-9ca5-ad20464c008d

theorem solution (a : Nat) : ∀ b : Nat, a + b = b + a := by
  intro b; exact Nat.add_comm a b
