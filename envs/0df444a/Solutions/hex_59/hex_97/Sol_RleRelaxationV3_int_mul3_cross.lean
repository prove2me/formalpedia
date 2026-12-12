-- Prove2me | solution 1 for RleRelaxationV3.int_mul3_cross
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:57:24.89874+00:00
-- url     : https://prove2.me/submissions/ba43591f-4e0b-4acf-bec5-bb95226e86dd

import Mathlib.Tactic.Ring
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Linarith
import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (a1 a2 b1 b2 c : Int) : (a1 * b2 * c) * (a2 * b1 * c) = a1 * a2 * b1 * b2 * (c * c) := by ring
