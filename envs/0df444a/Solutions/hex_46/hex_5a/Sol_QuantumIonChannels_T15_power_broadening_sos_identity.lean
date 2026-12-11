-- Prove2me | solution 1 for QuantumIonChannels.T15_power_broadening_sos_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:17:25.535774+00:00
-- url     : https://prove2.me/submissions/3e29fc20-0bc2-4bc9-a56c-85fed48cf671

import Mathlib

theorem solution (A y : Int) :
    4 * ((A + y) * (A + y) * (A + y)) - 27 * A * (y * y)
    = (y - 2 * A) * (y - 2 * A) * (4 * y + A) := by
  ring
