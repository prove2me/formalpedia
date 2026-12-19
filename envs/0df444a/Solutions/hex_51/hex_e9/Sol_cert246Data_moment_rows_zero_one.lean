-- Prove2me | solution 1 for cert246Data.moment_rows_zero_one
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:40:10.280897+00:00
-- url     : https://prove2.me/submissions/a9558998-8685-4942-88bc-c864236407fb

import Definitions.hex_f2.hex_e0.Def_PG246_FirstLevelsData
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
theorem solution (t : ℕ) (ht : t < 272) :
    cert246Data.nilBaseCheck cert246Data.nilLevelShift0 cert246Data.nilLevelPmask0 cert246Data.nilLevelWidth0 cert246Data.nilLevelMask0 cert246Data.sigEnc cert246Data.nilLevelT0 t (t + 1) (t * (t + 1) / 2) = true ∧
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift1 cert246Data.nilLevelPmask1 cert246Data.nilLevelWidth1 cert246Data.nilLevelMask1 cert246Data.nilLevelShift0 cert246Data.nilLevelPmask0 cert246Data.nilLevelWidth0 cert246Data.nilLevelMask0 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 1 cert246Data.nilLevelT1 cert246Data.nilLevelT0 t (t + 1) (t * (t + 1) / 2) = true := by
  constructor <;> interval_cases t <;> exact Eq.refl true
