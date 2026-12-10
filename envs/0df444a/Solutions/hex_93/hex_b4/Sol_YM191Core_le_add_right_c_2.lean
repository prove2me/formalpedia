-- Prove2me | solution 2 for YM191Core.le_add_right_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:32:45.17189+00:00
-- url     : https://prove2.me/submissions/968e2d4a-cc6a-485b-b330-80ad5a09cf77

theorem solution (a : Nat) : ∀ b : Nat, a ≤ a + b
  | 0 => Nat.le.refl
  | b + 1 => Nat.le.step (solution a b)
