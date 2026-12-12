-- Prove2me | solution 1 for RleRelaxationV3.int_cancel3_helper
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:57:27.369158+00:00
-- url     : https://prove2.me/submissions/4eac2b06-e0d5-4859-9d0c-acd50507a39b

import Mathlib.Tactic.Ring
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Linarith
import Definitions.hex_82.hex_4e.Def_RleRelaxationV3_8MRSX3

open RleRelaxationV3

theorem solution (n d b c : Int) (h : 102 * (n * b * c) = 25 * (d * b * c)) : (102 * n - 25 * d) * (b * c) = 0 := by ring_nf; ring_nf at h; linarith
