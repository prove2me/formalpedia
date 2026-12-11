-- Prove2me | solution 1 for HadamardRenyiCore.vplus_collision_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:58:57.958586+00:00
-- url     : https://prove2.me/submissions/30193a27-f6af-4c4b-9bf1-c03db0b305cf

import Mathlib
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (s : Int) :
    (s + 1) * (s + 1) * (s + 1) + (s - 1) = s * (s * s + 3 * s + 4) := by ring
