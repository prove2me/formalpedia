-- Prove2me | solution 1 for QuantumIonChannels.T17_optimal_drive_attains_equality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:18:08.395325+00:00
-- url     : https://prove2.me/submissions/3751a402-ee3e-4a23-946c-9880163a0893

import Mathlib

theorem solution (A : Int) :
    4 * ((A + 2 * A) * (A + 2 * A) * (A + 2 * A)) = 27 * A * ((2 * A) * (2 * A)) := by
  ring
