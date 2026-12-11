-- Prove2me | solution 1 for QuantumChemotaxis.T11_saturation_invariant_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T06:55:49.852605+00:00
-- url     : https://prove2.me/submissions/9b3c4454-32a8-476c-ae04-a11a0babf8c1

import Mathlib

theorem solution (A d : Int) :
    (A * A + d * d) * (A * A + d * d) * (2 * (A * A - d * d)) -
    2 * ((A * A + d * d) * (A * A + d * d)) * (A * A - d * d) = 0 := by ring
