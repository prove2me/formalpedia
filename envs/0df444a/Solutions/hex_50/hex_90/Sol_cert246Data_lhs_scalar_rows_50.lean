-- Prove2me | solution 1 for cert246Data.lhs_scalar_rows_50
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:39:28.76512+00:00
-- url     : https://prove2.me/submissions/cc1ab67c-8965-425f-9d6e-e0795f79e89c

import Definitions.hex_25.hex_f3.Def_PG246_ScalarData
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000
theorem solution (d : ℕ) (hd : d ≤ 50) :
    cert246Data.lhsScalarRowCheck 50 25 25 51 6 63 1024
      cert246Data.lhsScalarMask cert246Data.lhsScalarT d = true := by
  interval_cases d <;> exact Eq.refl true
