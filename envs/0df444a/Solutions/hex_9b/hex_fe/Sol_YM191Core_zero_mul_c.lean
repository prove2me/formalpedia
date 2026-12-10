-- Prove2me | solution 1 for YM191Core.zero_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:28:39.056491+00:00
-- url     : https://prove2.me/submissions/148cffff-4c4e-4f81-a002-98a7a676f20e

theorem solution : ∀ a : Nat, 0 * a = 0 := by
  intro a; induction a with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, ih]
