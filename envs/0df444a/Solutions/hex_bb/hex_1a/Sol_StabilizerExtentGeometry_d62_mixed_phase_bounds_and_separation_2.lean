-- Prove2me | solution 2 for StabilizerExtentGeometry.d62_mixed_phase_bounds_and_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:07:03.218892+00:00
-- url     : https://prove2.me/submissions/ac6f39aa-baaf-4cb4-a582-8e70bc0b4e36

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem solution :
    10 * 10 + 6 * 6 < 200 ∧
    8 * 8 + 8 * 8 < 200 ∧
    6 * 6 + 10 * 10 < 200 ∧
    196 < 200 ∧
    32 * 5 < 12 * 15 := by
  decide
