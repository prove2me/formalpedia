-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_224
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:19.838391+00:00
-- url     : https://prove2.me/submissions/9266c321-8205-4f57-8ced-c624ff0ad349

import Definitions.hex_81.hex_c8.Def_RealPinwheel_FiveSixths_WitnessD8_224
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 28, witnessCheck (witnessD8_224 j) = true ∧ (witnessD8_224 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
