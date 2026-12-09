-- Prove2me | solution 1 for TwinModuleCore.twin_three_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:18:00.250418+00:00
-- url     : https://prove2.me/submissions/27b128f6-6840-498c-82d8-00bdb88d2629

theorem solution (m1 m2 m3 : Nat) (h1 : 2 ≤ m1) (h2 : 2 ≤ m2) (h3 : 2 ≤ m3) :
    (m1 - 2) + (m2 - 2) + (m3 - 2) + 6 = m1 + m2 + m3 := by
  omega
