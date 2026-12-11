-- Prove2me | solution 1 for HadamardRenyiCore.expand_sq_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:59:00.212886+00:00
-- url     : https://prove2.me/submissions/882e38c2-bfb9-4c2e-ae08-dfd573c213a0

import Mathlib
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by ring
