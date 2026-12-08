-- Prove2me | solution 1 for GraphProductCore.consecutive_coprime
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:42:01.286511+00:00
-- url     : https://prove2.me/submissions/d681bc2e-ddf3-42e8-adfd-ed208313a170

theorem solution (n : Nat) :
    Nat.gcd n (n + 1) = 1 := by
  rw [Nat.add_comm n 1, Nat.gcd_add_self_right, Nat.gcd_one_right]
