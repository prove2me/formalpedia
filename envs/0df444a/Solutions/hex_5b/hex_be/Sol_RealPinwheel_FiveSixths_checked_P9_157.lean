-- Prove2me | solution 1 for RealPinwheel.FiveSixths.checked_P9_157
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-18T08:03:21.752202+00:00
-- url     : https://prove2.me/submissions/e3ff3804-6e67-478a-8db7-bd477de9ca99

import Definitions.hex_b6.hex_1e.Def_RealPinwheel_FiveSixths_WitnessP9_157
open RealPinwheel.FiveSixths
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem solution : ∀ j : Fin 16, witnessCheck (witnessP9_157 j) = true ∧ (witnessP9_157 j).length ≤ 1800 := by
  intro j
  fin_cases j <;> decide +kernel
