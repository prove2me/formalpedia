-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.tuza_upgraded_bootstrapped_cluster_bound
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:49:01.279386+00:00
-- url     : https://prove2.me/submissions/c2cb9d04-4294-4e54-bf71-d9113371f26f

import Mathlib.Analysis.Real.Sqrt
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Theorems.hex_7f.hex_02.Thm_TuzaBelowEightThirds_TuzaEndToEnd_cluster_lift
import Theorems.hex_fc.hex_82.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tuza_upgraded_bootstrapped_nonempty_cluster

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem solution
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    1149087 * tau G + 43527 * cDelta G ≤ 3062375 * nu G :=
  cluster_lift (fun G' _ hnu => tuza_upgraded_bootstrapped_nonempty_cluster G' hnu) G
