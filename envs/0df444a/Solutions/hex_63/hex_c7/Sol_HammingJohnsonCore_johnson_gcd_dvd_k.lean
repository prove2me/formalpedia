-- Prove2me | solution 1 for HammingJohnsonCore.johnson_gcd_dvd_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:30:28.34323+00:00
-- url     : https://prove2.me/submissions/29780022-5196-43bf-86ae-113c57f756b9

theorem solution (n k : Nat) :
    Nat.gcd n k ∣ k :=
  Nat.gcd_dvd_right n k
