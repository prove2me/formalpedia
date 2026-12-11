-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm02_phi_multiplicity_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:37:27.768908+00:00
-- url     : https://prove2.me/submissions/c1b81988-c0ed-4113-9f46-9671f068e80c

theorem solution (N : Int) :
    N * (N * N - 2) + N = N * (N * N - 1) := by
  grind
