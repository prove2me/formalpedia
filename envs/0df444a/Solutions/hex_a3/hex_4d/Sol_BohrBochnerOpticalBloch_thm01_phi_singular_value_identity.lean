-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm01_phi_singular_value_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:37:11.075097+00:00
-- url     : https://prove2.me/submissions/714638d5-60bf-471c-9286-8d92d78c0fbc

theorem solution (N : Int) :
    N + N * (N * N - 1) = N * (N * N) := by
  grind
