-- Prove2me | solution 1 for OV87.pg32_comp_vertex_critical
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:32:18.071275+00:00
-- url     : https://prove2.me/submissions/ccd9222e-1c57-4e77-8fe6-05130612f75e

import Definitions.hex_dd.hex_68.Def_OV87

open OV87 in
theorem solution :
    ((coverMask compMask [1, 2] ||| maskBit [3, 7, 11]) == full15) = true ∧
    (((coverMask compMask [3, 7, 11] ||| maskBit [1, 2]) &&& full15Minus0) == full15Minus0) = true := by
  decide
