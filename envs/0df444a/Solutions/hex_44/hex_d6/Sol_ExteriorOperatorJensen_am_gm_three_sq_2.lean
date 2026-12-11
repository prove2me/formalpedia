-- Prove2me | solution 2 for ExteriorOperatorJensen.am_gm_three_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:06:13.74127+00:00
-- url     : https://prove2.me/submissions/1b853b63-ff57-4e70-b672-c2f4adb6dc81

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open ExteriorOperatorJensen

theorem solution (a b c : Int) : a * b + b * c + c * a ≤ a * a + b * b + c * c := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
