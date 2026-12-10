-- Prove2me | solution 2 for BrauerEPRMatching.c4_eigenvalue_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:58:33.360433+00:00
-- url     : https://prove2.me/submissions/dc75f21e-cfd3-4adf-9367-5024cc1cdc9b

theorem solution (d : Int) :
    2 * (d + (2 - 2) + (2 - 1)) = 4 + (d - 1) * 2 := by
  omega
