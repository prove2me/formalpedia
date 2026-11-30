-- Prove2me | solution 1 for RealPinwheel.FiveSixths.checked_P9_244
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-18T08:55:16.9992+00:00
-- url     : https://prove2.me/submissions/b910453d-4585-4824-83cd-199e26a0d94d

import Definitions.hex_d2.hex_b6.Def_RealPinwheel_FiveSixths_WitnessP9_244
open RealPinwheel.FiveSixths
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem solution : ∀ j : Fin 31, witnessCheck (witnessP9_244 j) = true ∧ (witnessP9_244 j).length ≤ 1800 := by
  intro j
  fin_cases j <;> decide +kernel
