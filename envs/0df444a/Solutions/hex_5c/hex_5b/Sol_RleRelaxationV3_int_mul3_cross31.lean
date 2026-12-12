-- Prove2me | solution 1 for RleRelaxationV3.int_mul3_cross31
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:57:26.648231+00:00
-- url     : https://prove2.me/submissions/dbba9fc3-22b1-4205-b1ab-914dc32b1f69

import Mathlib.Tactic.Ring
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Linarith
import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (a3 a1 d1 d2 d3 : Int) : (a3 * d1 * d2) * (a1 * d2 * d3) = a3 * a1 * d3 * d1 * (d2 * d2) := by ring
