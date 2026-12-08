-- Prove2me | solution 2 for SkewTournamentSNFCore.paley_tourn_pow_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:11:28.741405+00:00
-- url     : https://prove2.me/submissions/2d01ea7a-470b-4023-ad6e-ac82a86692fe

theorem solution (q k : Nat) : q * q ^ (2 * k) = q ^ (2 * k + 1) := by
  rw [Nat.pow_succ, Nat.mul_comm]
