-- Prove2me | solution 1 for QuantumCRNT.T32_ring_L3_exact_cubic_factorization
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:41:13.980086+00:00
-- url     : https://prove2.me/submissions/81fe43f7-7d85-4102-a5db-bbcbc03c4f0a

import Mathlib.Tactic.Ring

theorem solution (lam s : Int) :
    (lam + s) * (lam * lam + 3 * s * lam + 4 * (s * s)) =
    lam * lam * lam + 4 * s * (lam * lam) + 7 * (s * s) * lam + 4 * (s * s * s) := by ring
