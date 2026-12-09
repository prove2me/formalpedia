-- Prove2me | solution 1 for FrontierF131.tree_k2_equivalence_rank_preservation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:49:11.845127+00:00
-- url     : https://prove2.me/submissions/b00edab3-884a-4445-90ff-7e53004a2e63

theorem solution (n_t q : Nat) :
    (n_t - 1) + (q - 1) = (n_t - 1) * (2 - 1) + (q - 1) := by
  omega
