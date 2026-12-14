-- Prove2me | solution 2 for Sabidussi.tripleDifference_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:08.209172+00:00
-- url     : https://prove2.me/submissions/81ee1321-1a7c-4ed4-aa80-55274f14ac6c

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Definitions.hex_5a.hex_56.Def_Sabidussi_Color
set_option autoImplicit true
open Sabidussi
open scoped BigOperators
set_option maxHeartbeats 120000
theorem solution (t : Color) : tripleDifference t 0 = t := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
