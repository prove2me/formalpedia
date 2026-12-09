-- Prove2me | solution 1 for TwinModuleCore.twin_single_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:17:32.172085+00:00
-- url     : https://prove2.me/submissions/d11ef187-025f-46ad-a2ab-9bb2b0992932

theorem solution (m r : Nat) (hm : 2 ≤ m) :
    (m - 2) + 2 + r = m + r := by
  omega
