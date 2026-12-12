-- Prove2me | solution 1 for StabilizerExtentGeometry.bravyi_gosset_t_state_radical_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:03:58.313023+00:00
-- url     : https://prove2.me/submissions/6a77a6f3-a8ea-4602-ad4d-6af6d66710e2

import Definitions.hex_12.hex_45.Def_StabilizerExtentGeometry_83JB5A

open StabilizerExtentGeometry

theorem solution :
    (2 + (3 * 2 + 2 * (-2 : Int) * (-1)) + 4 = 4 * 4) ∧
    (1 + (3 * (-1 : Int) + (-2) * 2) + (-2) = 4 * (-2)) := by
  decide
