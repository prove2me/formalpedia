-- Prove2me | solution 1 for SinkhornTropicalCore.benchmark_5x5_karp_levels_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:11:06.266245+00:00
-- url     : https://prove2.me/submissions/8ecc2b31-0f89-4c5e-8bcd-1e72eeed3f0e

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution :
    let m1 : Int := 3 -- 2 * (3/2)
    let m2 : Int := 5 -- 2 * (5/2)
    let m3 : Int := 8 -- 2 * 4
    let mult1 : Int := 2
    let mult2 : Int := 1
    let mult3 : Int := 1
    0 < m1 ∧ m1 < m2 ∧ m2 < m3 ∧ mult1 + mult2 + mult3 = 5 - 1 := by
  intros; decide
