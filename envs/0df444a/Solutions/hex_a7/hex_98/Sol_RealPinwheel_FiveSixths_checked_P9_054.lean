-- Prove2me | solution 1 for RealPinwheel.FiveSixths.checked_P9_054
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-18T05:27:47.580612+00:00
-- url     : https://prove2.me/submissions/b9baf458-c4bf-4b63-98f1-854dedb96040

import Definitions.hex_d8.hex_8b.Def_RealPinwheel_FiveSixths_WitnessP9_054
open RealPinwheel.FiveSixths
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem solution : ∀ j : Fin 6, witnessCheck (witnessP9_054 j) = true ∧ (witnessP9_054 j).length ≤ 1800 := by
  intro j
  fin_cases j <;> decide +kernel
