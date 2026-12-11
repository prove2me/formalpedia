-- Prove2me | solution 1 for QuantumChemotaxis.T33_sos_c_le_3_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T07:02:59.856297+00:00
-- url     : https://prove2.me/submissions/614edda4-8833-4631-b6b7-b027cc814383

import Mathlib.Tactic

theorem solution (w : Int) :
    4 * (16 * ((1 + w) * ((1 + w) * (1 + w))) - 27 * (w * (w + 3))) =
    16 * (w * ((2 * w - 1) * (2 * w - 1))) + 37 * ((2 * w - 1) * (2 * w - 1)) + 27 := by ring
