-- Prove2me | solution 1 for OV99.quantum_design_census_and_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:00:19.289145+00:00
-- url     : https://prove2.me/submissions/6970a1c2-8aff-46ab-b38e-68c8f0984f2d

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution :
    (1 * 2 = 1 * 2 ∧ 1 * 2 < 3 * 2) ∧
    (1 * 1 = 1 * 1 ∧ 1 * 5 < 12 * 1) ∧
    (1 * 3 < 4 * 1 ∧ 4 * 5 < 12 * 3) ∧
    (3 * 4 < 7 * 2 ∧ 7 * 3 < 10 * 4) ∧
    (2 * 5 < 12 * 1 ∧ 12 * 7 < 30 * 5) ∧
    (3 * 21 < 86 * 1 ∧ 86 * 9 < 56 * 21) ∧
    (5 * 11 < 82 * 1 ∧ 82 * 13 < 132 * 11) ∧
    (3 * 5 < 19 * 1 ∧ 19 * 11 < 72 * 5) ∧
    (9 * 14 < 81 * 2 ∧ 81 * 7 < 66 * 14) ∧
    (6 * 4 < 5 * 5 ∧ 5 * 2 < 3 * 4) := by
  decide
