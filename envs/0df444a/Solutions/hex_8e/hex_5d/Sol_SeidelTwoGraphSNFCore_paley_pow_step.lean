-- Prove2me | solution 1 for SeidelTwoGraphSNFCore.paley_pow_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:56:44.086862+00:00
-- url     : https://prove2.me/submissions/a12972fd-4ef8-4285-9262-91ecac67f4e9

theorem solution (q k : Nat) (hk : k ≥ 1) :
    q ^ (2 * k - 1) * q = q ^ (2 * k) := by
  rw [← Nat.pow_succ]
  congr 1
  omega
