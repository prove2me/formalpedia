-- Prove2me | solution 1 for RGraphMycielskianSNFCore.mycielskian_clique_div
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T14:53:49.29231+00:00
-- url     : https://prove2.me/submissions/48546c2e-db61-4f86-895e-04102c34d2ca

theorem solution (n : Nat) :
    (n - 1) ∣ n * (n - 1) :=
  Nat.dvd_mul_left (n - 1) n
