-- Prove2me | solution 2 for TransitiveTournamentPGST.euler_phase_sum_exact_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:21:52.527173+00:00
-- url     : https://prove2.me/submissions/01f7a11e-b4f5-4037-82fd-d32b64458e63

import Mathlib.Tactic

theorem solution (q a m : Int) :
    (q * a + m * q * (q - 1)) - q * (q * a) = q * (q - 1) * (m - a) := by ring
