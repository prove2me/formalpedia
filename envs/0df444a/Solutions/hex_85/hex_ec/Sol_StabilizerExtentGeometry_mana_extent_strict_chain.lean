-- Prove2me | solution 1 for StabilizerExtentGeometry.mana_extent_strict_chain
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T01:03:21.599041+00:00
-- url     : https://prove2.me/submissions/11766542-7348-48ba-95f2-7e71f06922b1

import Mathlib.Tactic

theorem solution :
    3 * 3 < 5 * 2 ∧
    5 * 5 < 3 * (3 * 3) ∧
    3 < 2 * 2 := by norm_num
