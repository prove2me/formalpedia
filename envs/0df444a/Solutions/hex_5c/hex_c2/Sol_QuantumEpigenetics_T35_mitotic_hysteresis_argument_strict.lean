-- Prove2me | solution 1 for QuantumEpigenetics.T35_mitotic_hysteresis_argument_strict
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:03:20.789844+00:00
-- url     : https://prove2.me/submissions/10f7fa3d-5155-43ba-be50-cf15d65f6deb

import Mathlib.Tactic

theorem solution (d q : Int) (hd : 3 ≤ d) (hq : 0 < q) : d * (1 - q) + q < d - q := by nlinarith [mul_pos hq (show (0:Int) < d - 2 by omega)]
