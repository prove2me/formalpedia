-- Prove2me | solution 2 for ExteriorOperatorJensen.operator_jensen_trace_cancel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:06:56.456473+00:00
-- url     : https://prove2.me/submissions/3748ea91-4d38-4fc5-a295-7b39397d6ef3

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open ExteriorOperatorJensen

theorem solution (a L : Int) :
    L - (1 - a) * L = a * L := by ring
