-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D7_009
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:45:13.371853+00:00
-- url     : https://prove2.me/submissions/e62cc547-0885-4867-9715-22e7975bc6e9

import Definitions.hex_b3.hex_a5.Def_RealPinwheel_FiveSixths_WitnessD7_009
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 10, witnessCheck (witnessD7_009 j) = true ∧ (witnessD7_009 j).length ≤ 352 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
