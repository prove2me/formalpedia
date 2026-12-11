-- Prove2me | solution 1 for QuantumEpidemiology.T19_bhatia_mirsky_saturation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:21:59.538944+00:00
-- url     : https://prove2.me/submissions/beba906a-e0a8-4c50-bb9e-adfae2a54a63

import Mathlib.Tactic

theorem solution (c : Int) :
    4 * (c * c) * (c * c) = (c * c + c * c) * (c * c + c * c) := by ring
