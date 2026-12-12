-- Prove2me | solution 1 for MatroidHStarCore.int_pow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:33:51.660339+00:00
-- url     : https://prove2.me/submissions/adc02696-7874-428e-93b2-db6bca522192

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem solution (x : Int) (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by positivity
