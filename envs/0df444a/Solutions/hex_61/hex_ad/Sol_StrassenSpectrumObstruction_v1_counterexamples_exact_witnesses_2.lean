-- Prove2me | solution 2 for StrassenSpectrumObstruction.v1_counterexamples_exact_witnesses
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:46:13.441546+00:00
-- url     : https://prove2.me/submissions/e413f293-6244-4e5e-a568-446dddf334fb

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem solution :
    (3 : Int) ^ 2 > 8 ∧ (20 - 10 : Int) ^ 2 > 16 * 6 := by
  decide
