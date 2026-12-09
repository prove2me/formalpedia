-- Prove2me | solution 1 for DistanceLaplacianSNFCore.twin_alpha_gap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:50:41.828511+00:00
-- url     : https://prove2.me/submissions/56921bc0-ad2c-4c3d-ac42-8583a3340c3d

theorem solution (t c : Nat) (hc : c <= t) : (t + c) - (t - c) = 2 * c := by
  omega
