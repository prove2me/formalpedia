-- Prove2me | solution 1 for TwinModuleCore.twin_local_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:18:16.786836+00:00
-- url     : https://prove2.me/submissions/513cdec0-6a6d-4e89-80a6-94ec92b31c1e

theorem solution (m r : Nat) (hm : 1 ≤ m) :
    (m - 1) + (1 + r) = m + r := by
  omega
