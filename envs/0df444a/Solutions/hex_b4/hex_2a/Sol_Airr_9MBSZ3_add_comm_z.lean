-- Prove2me | solution 1 for Airr_9MBSZ3.add_comm_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:59:27.245748+00:00
-- url     : https://prove2.me/submissions/4bff4e65-d32b-48a4-bbc8-615b0e3903c0

theorem solution (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (Nat.zero_add a).symm
  | b + 1 =>
    have ih := solution a b
    have h1 : a + (b + 1) = (a + b) + 1 := rfl
    have h2 : (b + a) + 1 = (b + 1) + a := (Nat.succ_add b a).symm
    h1.trans ((congrArg Nat.succ ih).trans h2)
