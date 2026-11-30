-- Prove2me | solution 1 for RealPinwheel.FiveSixths.task_checked_P9_000_0
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-18T05:05:57.539429+00:00
-- url     : https://prove2.me/submissions/0d871d67-3587-44b5-a725-9688ada69b5e

import Definitions.hex_fc.hex_b4.Def_RealPinwheel_FiveSixths_TaskWitnessCheck
import Definitions.hex_95.hex_f1.Def_RealPinwheel_FiveSixths_WitnessP9_000
open RealPinwheel.FiveSixths
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem solution (j : Fin 1) (i : Fin 3) : taskWitnessCheck (witnessP9_000 j) (⟨0 + i.val, by omega⟩ : Fin 9) = true := by
  fin_cases j <;> fin_cases i <;> decide +kernel
