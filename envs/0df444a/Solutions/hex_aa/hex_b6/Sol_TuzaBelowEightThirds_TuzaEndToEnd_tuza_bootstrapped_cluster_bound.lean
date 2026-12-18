-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.tuza_bootstrapped_cluster_bound
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:51:05.722477+00:00
-- url     : https://prove2.me/submissions/c6f356ce-61e4-41a3-ac56-c0dbf1a85178

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Std
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Theorems.hex_7f.hex_02.Thm_TuzaBelowEightThirds_TuzaEndToEnd_cluster_lift
import Theorems.hex_f2.hex_1a.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tuza_bootstrapped_nonempty_cluster

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem solution (G : SimpleGraph V) [DecidableRel G.Adj] :
    1149087 * tau G + 43315 * cDelta G ≤ 3062375 * nu G :=
  cluster_lift (fun G' _ hnu => tuza_bootstrapped_nonempty_cluster G' hnu) G
