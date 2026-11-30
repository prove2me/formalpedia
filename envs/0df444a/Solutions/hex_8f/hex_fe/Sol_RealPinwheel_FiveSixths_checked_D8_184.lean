-- Prove2me | solution 1 for RealPinwheel.FiveSixths.checked_D8_184
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-18T06:34:50.217296+00:00
-- url     : https://prove2.me/submissions/678d4d1b-13a8-4b76-a316-11b8e3fabc4d

import Definitions.hex_e4.hex_e8.Def_RealPinwheel_FiveSixths_WitnessD8_184
open RealPinwheel.FiveSixths
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem solution : ∀ j : Fin 20, witnessCheck (witnessD8_184 j) = true ∧ (witnessD8_184 j).length ≤ 608 := by
  intro j
  fin_cases j <;> decide +kernel
