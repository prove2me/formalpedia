-- Prove2me | solution 1 for LovaszTriangleFree.cauchy_star_degree_barrier_ge_five
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:42:31.890732+00:00
-- url     : https://prove2.me/submissions/2571663e-c6fe-424c-9a45-667896d6955b

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution (d m : Nat)
    (hcauchy : d ≤ m * m)
    (hgt3 : 2 * m < d) :
    5 ≤ d := by
  by_contra h
  have : m ≤ 2 := by nlinarith
  interval_cases m <;> omega