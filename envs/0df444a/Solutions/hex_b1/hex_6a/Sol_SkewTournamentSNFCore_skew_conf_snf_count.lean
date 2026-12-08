-- Prove2me | solution 1 for SkewTournamentSNFCore.skew_conf_snf_count
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:03:21.062171+00:00
-- url     : https://prove2.me/submissions/5a9278a8-74d2-4583-b8a8-7ee8f853a386


theorem solution (k : Nat) : (2 * k + 2) + (2 * k + 2) = 4 * k + 4 := by
  first | omega | (rw [Nat.pow_succ, Nat.mul_comm]) | grind
