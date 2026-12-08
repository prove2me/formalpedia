-- Prove2me | solution 1 for SkewTournamentSNFCore.paley_tourn_cofactor_exp
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:03:05.133089+00:00
-- url     : https://prove2.me/submissions/953c1ae6-1c82-4aed-abfd-a9800f48ad40


theorem solution (k : Nat) : 2 * k + 1 = (2 * k) + 1 := by
  first | omega | (rw [Nat.pow_succ, Nat.mul_comm]) | grind
