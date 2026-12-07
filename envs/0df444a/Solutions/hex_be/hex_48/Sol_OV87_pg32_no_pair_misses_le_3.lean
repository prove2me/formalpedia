-- Prove2me | solution 1 for OV87.pg32_no_pair_misses_le_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:30:43.853676+00:00
-- url     : https://prove2.me/submissions/8bd422b4-96a4-487d-999e-c25aab9a87e0

import Definitions.hex_dd.hex_68.Def_OV87

open OV87 in
theorem solution :
    hasSmallMiss incMask 1 4 = false ∧ hasSmallMiss incMask 2 3 = false := by
  decide
