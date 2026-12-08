-- Prove2me | solution 1 for SkewTournamentSNFCore.paley_join_factor_count
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:03:19.146394+00:00
-- url     : https://prove2.me/submissions/ec695a34-e664-41bb-b20f-29914b118d1c


theorem solution (a b : Nat) :
    (2 * a + 2 * b + 4) + (2 * a) + (2 * b) + 2 = (4 * a + 3) + (4 * b + 3) := by
  first | omega | (rw [Nat.pow_succ, Nat.mul_comm]) | grind
