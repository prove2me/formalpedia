-- Prove2me | solution 1 for DistanceMatrixSNFCore.hypercube_core_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:46:14.034058+00:00
-- url     : https://prove2.me/submissions/506d072e-d49a-42d9-9ab6-a53dfb787ccc

theorem solution : ∀ k : Nat, k + 1 ≤ 2 ^ k
  | 0 => by decide
  | k + 1 => by
    have ih := solution k
    rw [Nat.pow_succ]
    omega
