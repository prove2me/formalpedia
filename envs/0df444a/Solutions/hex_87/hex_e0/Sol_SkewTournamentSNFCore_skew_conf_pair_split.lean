-- Prove2me | solution 1 for SkewTournamentSNFCore.skew_conf_pair_split
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:03:09.809501+00:00
-- url     : https://prove2.me/submissions/3ca3ac1b-9ed0-407f-9994-f71c79ac644e


theorem solution (k : Nat) : (k + 1) + (k + 1) = 2 * k + 2 := by
  first | omega | (rw [Nat.pow_succ, Nat.mul_comm]) | grind
