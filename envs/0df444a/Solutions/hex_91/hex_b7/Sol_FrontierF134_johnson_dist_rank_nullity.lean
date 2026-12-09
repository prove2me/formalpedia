-- Prove2me | solution 1 for FrontierF134.johnson_dist_rank_nullity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:23:11.561384+00:00
-- url     : https://prove2.me/submissions/bf862893-5ebf-4f48-abc9-777777faec4b

theorem solution (n : Nat) (hn : 3 ≤ n) :
    2 * n + n * (n - 3) = n * (n - 1) := by
  have h1 : n - 1 = 2 + (n - 3) := by omega
  rw [h1, Nat.mul_add, Nat.mul_comm n 2]
