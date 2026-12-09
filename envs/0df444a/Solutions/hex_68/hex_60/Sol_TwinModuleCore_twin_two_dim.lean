-- Prove2me | solution 1 for TwinModuleCore.twin_two_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:17:48.883765+00:00
-- url     : https://prove2.me/submissions/04e34169-0dca-4cad-9c9c-8779183f17c9

theorem solution (m1 m2 r : Nat) (h1 : 2 ≤ m1) (h2 : 2 ≤ m2) :
    (m1 - 2) + (m2 - 2) + 4 + r = m1 + m2 + r := by
  omega
