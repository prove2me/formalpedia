-- Prove2me | solution 1 for YM191Core.le_add_right_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:28:38.070858+00:00
-- url     : https://prove2.me/submissions/e756d0f1-ffe3-42f1-b842-60b8ac2421c2

theorem solution (a : Nat) : ∀ b : Nat, a ≤ a + b := by
  intro b; omega
