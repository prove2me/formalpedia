-- Prove2me | solution 1 for F129LineJoinMultipartiteCore.join_edge_handshake
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:33:36.190745+00:00
-- url     : https://prove2.me/submissions/ad4f5cc6-a6db-4142-a2e0-9ba5d7ecc8a7

theorem solution (n1 n2 m1 m2 : Nat) :
    (2 * m1 + n1 * n2) + (2 * m2 + n1 * n2) = 2 * (m1 + m2 + n1 * n2) := by
  omega
