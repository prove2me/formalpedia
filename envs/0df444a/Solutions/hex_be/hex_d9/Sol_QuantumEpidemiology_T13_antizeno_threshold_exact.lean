-- Prove2me | solution 1 for QuantumEpidemiology.T13_antizeno_threshold_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:20:25.514033+00:00
-- url     : https://prove2.me/submissions/76481dbf-1913-44f9-99be-8ef56b045d0e

import Mathlib

theorem solution (bs d g gp : Int)
    (hth : gp * (bs - d * g) = d * g * g) :
    bs * gp = d * g * (g + gp) := by linarith
