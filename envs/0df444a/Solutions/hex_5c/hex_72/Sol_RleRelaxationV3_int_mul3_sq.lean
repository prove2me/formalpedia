-- Prove2me | solution 1 for RleRelaxationV3.int_mul3_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:57:24.041512+00:00
-- url     : https://prove2.me/submissions/544d5f6b-e0b9-4971-9b34-bc4a7fc4b8d0

import Mathlib.Tactic.Ring
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Linarith
import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (a b c : Int) : (a * b * c) * (a * b * c) = a * a * (b * b) * (c * c) := by ring
