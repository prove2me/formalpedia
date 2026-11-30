-- Prove2me | solution 1 for RealPinwheel.FiveSixths.checked_P9_220
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-18T08:42:58.637905+00:00
-- url     : https://prove2.me/submissions/630ffcea-44a5-4845-8be7-e94c781521ac

import Definitions.hex_ec.hex_fe.Def_RealPinwheel_FiveSixths_WitnessP9_220
open RealPinwheel.FiveSixths
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem solution : ∀ j : Fin 26, witnessCheck (witnessP9_220 j) = true ∧ (witnessP9_220 j).length ≤ 1800 := by
  intro j
  fin_cases j <;> decide +kernel
