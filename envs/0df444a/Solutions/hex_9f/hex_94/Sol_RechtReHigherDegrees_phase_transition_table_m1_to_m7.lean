-- Prove2me | solution 1 for RechtReHigherDegrees.phase_transition_table_m1_to_m7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:30:43.512316+00:00
-- url     : https://prove2.me/submissions/de7fd8e6-8c63-4cb9-bf1b-3d3034784e98

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution :
    (15 : Int) - 8 = 7 ∧ (21 : Int) - 11 = 10 ∧
    (6 : Int) < 8 ∧ (7 : Int) < 8 ∧ (10 : Int) < 11 := by decide
