-- Prove2me | solution 1 for StrassenSpectrumObstruction.naive_geom_mean_strict_superadditivity_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:45:26.95098+00:00
-- url     : https://prove2.me/submissions/9a853e54-b5f1-4b7e-a573-6269944c633e

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem solution (a1 b1 a2 b2 : Int) :
    ((a1 + a2) * (b1 + b2) - a1 * b1 - a2 * b2) ^ 2 - 4 * (a1 * b1) * (a2 * b2) =
      (a1 * b2 - a2 * b1) ^ 2 := by grind
