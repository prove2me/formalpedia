-- Prove2me | solution 2 for BrauerEPRMatching.k3_eigenvalue_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:58:49.89256+00:00
-- url     : https://prove2.me/submissions/de594344-84fb-4171-927b-020ca13cb8dc

theorem solution (d : Int) :
    (2 * 1 + 1) * (2 * 1 + d - 1) - (d - 1) = 2 * (d + 2) := by
  omega
