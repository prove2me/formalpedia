-- Prove2me | solution 1 for TwinModuleCore.split_gcd_lcm_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:19:51.249733+00:00
-- url     : https://prove2.me/submissions/03e89cc7-323f-41e3-a80c-94de7c7147d7

theorem solution (a b : Nat) :
    Nat.gcd a (a + b) * Nat.lcm a (a + b) = a * (a + b) :=
  Nat.gcd_mul_lcm a (a + b)
