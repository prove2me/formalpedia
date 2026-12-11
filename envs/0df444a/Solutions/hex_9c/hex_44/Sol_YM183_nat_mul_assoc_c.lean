-- Prove2me | solution 1 for YM183.nat_mul_assoc_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:41:38.18698+00:00
-- url     : https://prove2.me/submissions/8e9331a3-26f4-4731-a793-170c9174037d

theorem solution (a b c : Nat) : (a * b) * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ (a * b) k, Nat.mul_succ b k, Nat.mul_add a (b * k) b, ih]
