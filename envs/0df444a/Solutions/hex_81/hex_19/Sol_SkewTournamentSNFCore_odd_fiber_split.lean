-- Prove2me | solution 1 for SkewTournamentSNFCore.odd_fiber_split
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T21:03:07.438487+00:00
-- url     : https://prove2.me/submissions/3ad0ab8c-fd53-46ac-9a35-a336c1a7a175


theorem solution (r : Nat) : 2 * r + 1 = 2 * r + 1 := by
  first | omega | (rw [Nat.pow_succ, Nat.mul_comm]) | grind
