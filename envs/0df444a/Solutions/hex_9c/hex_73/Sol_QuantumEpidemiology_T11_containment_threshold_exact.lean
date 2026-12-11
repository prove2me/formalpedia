-- Prove2me | solution 1 for QuantumEpidemiology.T11_containment_threshold_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:20:23.606707+00:00
-- url     : https://prove2.me/submissions/1fb33052-b5b4-4cb7-bea7-02f7dafa625b

import Mathlib

theorem solution (bs d g gp : Int)
    (hth : gp * (d * g - bs) = d * g * (bs - g)) :
    bs * (d * g + gp) = d * g * (g + gp) := by linarith
