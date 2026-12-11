-- Prove2me | solution 1 for QuantumEpidemiology.T28_spectrahedron_2d_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:23:38.52748+00:00
-- url     : https://prove2.me/submissions/6f50f0ac-34d5-41cb-8390-0e9557cb7d8f

import Mathlib.Tactic

theorem solution (a c D : Int) :
    a * a + c * c + 2 * (D - a) * (D - c) = D * D + (a + c - D) * (a + c - D) := by ring
