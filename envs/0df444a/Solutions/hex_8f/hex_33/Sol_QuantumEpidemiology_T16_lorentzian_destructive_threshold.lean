-- Prove2me | solution 1 for QuantumEpidemiology.T16_lorentzian_destructive_threshold
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:20:23.067219+00:00
-- url     : https://prove2.me/submissions/52401cf8-ec2b-447a-8dae-40fa75f31876

import Mathlib

theorem solution (bs g wsq : Int)
    (hth : wsq * (bs - 2 * g) = 2 * g * g * g) :
    bs * wsq = 2 * g * (g * g + wsq) := by linarith
