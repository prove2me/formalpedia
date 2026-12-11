-- Prove2me | solution 1 for YM190.mul_succ_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:48:29.48865+00:00
-- url     : https://prove2.me/submissions/c882adfa-6123-4938-865e-702df75e32a3

theorem solution (a b : Nat) : a * Nat.succ b = a * b + a := rfl
