-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_024
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:06.90648+00:00
-- url     : https://prove2.me/submissions/69521dc0-5ad1-4695-84ad-50fe6153a7a8

import Definitions.hex_8f.hex_22.Def_RealPinwheel_FiveSixths_WitnessD8_024
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 5, witnessCheck (witnessD8_024 j) = true ∧ (witnessD8_024 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
