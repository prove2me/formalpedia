-- Prove2me | solution 1 for FrontierF134.cp_dist_parity_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:22:54.653545+00:00
-- url     : https://prove2.me/submissions/f54da52a-2dfb-4fd1-9e55-accd98427c7e

theorem solution (n : Nat) :
    (n % 2 = 1 → (n - 1) % 2 = 0) ∧ (n % 2 = 0 → 1 ≤ n → (n - 1) % 2 = 1) := by
  constructor
  · intro hodd; omega
  · intro heven hn; omega
