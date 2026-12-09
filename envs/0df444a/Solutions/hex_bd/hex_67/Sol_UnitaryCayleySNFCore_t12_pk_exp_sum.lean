-- Prove2me | solution 1 for UnitaryCayleySNFCore.t12_pk_exp_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:59:54.489878+00:00
-- url     : https://prove2.me/submissions/413397d4-75f0-4f6a-99ff-d0fdd28ca2eb

theorem solution (n p : Nat) (hn : n >= 2 * p) (hp : p >= 3) :
    (p - 1) + (n - 2 * p + 2) + (p - 2) + 1 = n := by omega
