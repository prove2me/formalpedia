-- Prove2me | solution 1 for RealPinwheel.FiveSixths.checked_D8_031
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-18T04:43:31.832211+00:00
-- url     : https://prove2.me/submissions/2cf87c6e-775b-406b-b9f6-d2dd77fa20ff

import Definitions.hex_8a.hex_43.Def_RealPinwheel_FiveSixths_WitnessD8_031
open RealPinwheel.FiveSixths
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem solution : ∀ j : Fin 5, witnessCheck (witnessD8_031 j) = true ∧ (witnessD8_031 j).length ≤ 608 := by
  intro j
  fin_cases j <;> decide +kernel
