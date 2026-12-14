-- Prove2me | solution 2 for RealPinwheel.FiveSixths.checked_D8_025
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:44:07.111563+00:00
-- url     : https://prove2.me/submissions/b95fbceb-2bd2-4ce1-812d-9a65d8802d32

import Definitions.hex_25.hex_0f.Def_RealPinwheel_FiveSixths_WitnessD8_025
open RealPinwheel.FiveSixths
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution : ∀ j : Fin 5, witnessCheck (witnessD8_025 j) = true ∧ (witnessD8_025 j).length ≤ 608 := by
  first
  | decide
  | rfl
  | (intro j; first | decide | rfl)
  | (intro j; fin_cases j <;> first | decide | rfl)
