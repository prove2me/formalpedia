-- Prove2me | solution 2 for HadamardRenyiCore.expand_sq_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T17:06:52.495121+00:00
-- url     : https://prove2.me/submissions/2b43db35-dbc9-4d96-b3aa-e5705944d928

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Definitions.hex_f5.hex_e7.Def_HadamardRenyiCore_996SP0

open HadamardRenyiCore

theorem solution (a b : Int) :
    (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by ring
