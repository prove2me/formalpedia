-- Prove2me | solution 1 for CriticalSparseQ2.int_mul4_swap
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:28:29.452971+00:00
-- url     : https://prove2.me/submissions/75de06bc-91d1-4588-b042-0c5d2d054481

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open CriticalSparseQ2

theorem solution (a b c d : Int) : a * b * (c * d) = a * d * (b * c) := by
  ring
