-- Prove2me | solution 1 for StrassenSpectrumObstruction.v1_counterexamples_exact_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:45:28.008092+00:00
-- url     : https://prove2.me/submissions/971d5d25-17d5-4fbf-ba6f-cc67dcf7056a

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem solution :
    (3 : Int) ^ 2 > 8 ∧ (20 - 10 : Int) ^ 2 > 16 * 6 := by decide
