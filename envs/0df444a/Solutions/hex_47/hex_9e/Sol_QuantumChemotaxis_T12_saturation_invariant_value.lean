-- Prove2me | solution 1 for QuantumChemotaxis.T12_saturation_invariant_value
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T06:56:20.01318+00:00
-- url     : https://prove2.me/submissions/3a4fc0a7-0661-46cd-be5e-079357c2025c

import Mathlib

theorem solution (A d : Int) :
    2 * (A * A - d * d) * (A * A + d * d) + A * ((A * A + d * d) * (A * A + d * d)) =
    (A * A + d * d) * (A * (A * A + d * d) + 2 * (A * A - d * d)) := by ring
