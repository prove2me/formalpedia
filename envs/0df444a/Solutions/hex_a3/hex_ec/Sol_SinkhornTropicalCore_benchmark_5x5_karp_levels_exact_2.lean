-- Prove2me | solution 2 for SinkhornTropicalCore.benchmark_5x5_karp_levels_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:12:42.358979+00:00
-- url     : https://prove2.me/submissions/fa6f69ca-df0a-419b-b519-50040e419db6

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
  decide
