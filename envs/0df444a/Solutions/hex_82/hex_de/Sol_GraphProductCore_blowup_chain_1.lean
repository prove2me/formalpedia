-- Prove2me | solution 1 for GraphProductCore.blowup_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:27:53.9264+00:00
-- url     : https://prove2.me/submissions/ea38ac12-3833-4138-9007-1cd7170b0ba6

theorem solution (a m : Nat) :
    a ∣ (a * m) :=
  Nat.dvd_mul_right a m
