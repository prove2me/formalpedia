-- Prove2me | solution 2 for F129LineJoinMultipartiteCore.join_edge_handshake
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:18:09.690437+00:00
-- url     : https://prove2.me/submissions/9f4a90d4-c18e-4b87-800c-96d2aecc0da2

import Mathlib.Tactic.Ring

theorem solution (n1 n2 m1 m2 : Nat) :
    (2 * m1 + n1 * n2) + (2 * m2 + n1 * n2) = 2 * (m1 + m2 + n1 * n2) := by
  ring
