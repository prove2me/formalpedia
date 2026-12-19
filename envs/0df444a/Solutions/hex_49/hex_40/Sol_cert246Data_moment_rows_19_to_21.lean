-- Prove2me | solution 1 for cert246Data.moment_rows_19_to_21
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:52:13.952602+00:00
-- url     : https://prove2.me/submissions/3c498853-52b9-4a37-a7f7-2242581a3da1

import Definitions.hex_0e.hex_13.Def_PG246_UpperData
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000
theorem solution (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift19 cert246Data.nilLevelPmask19 cert246Data.nilLevelWidth19 cert246Data.nilLevelMask19 cert246Data.nilLevelShift18 cert246Data.nilLevelPmask18 cert246Data.nilLevelWidth18 cert246Data.nilLevelMask18 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 19 cert246Data.nilLevelT19 cert246Data.nilLevelT18 t (t + 1) (t * (t + 1) / 2) = true ∧
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift20 cert246Data.nilLevelPmask20 cert246Data.nilLevelWidth20 cert246Data.nilLevelMask20 cert246Data.nilLevelShift19 cert246Data.nilLevelPmask19 cert246Data.nilLevelWidth19 cert246Data.nilLevelMask19 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 20 cert246Data.nilLevelT20 cert246Data.nilLevelT19 t (t + 1) (t * (t + 1) / 2) = true ∧
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift21 cert246Data.nilLevelPmask21 cert246Data.nilLevelWidth21 cert246Data.nilLevelMask21 cert246Data.nilLevelShift20 cert246Data.nilLevelPmask20 cert246Data.nilLevelWidth20 cert246Data.nilLevelMask20 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 21 cert246Data.nilLevelT21 cert246Data.nilLevelT20 t (t + 1) (t * (t + 1) / 2) = true := by
  refine ⟨?_, ?_, ?_⟩ <;> interval_cases t <;> exact Eq.refl true
