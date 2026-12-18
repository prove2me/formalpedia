-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.tuza_cluster_bound
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:47:52.974483+00:00
-- url     : https://prove2.me/submissions/6621a6c8-58db-4074-9684-ceb0f3cec365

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
import Theorems.hex_46.hex_c1.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tuza_nonempty_cluster_bound

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem solution (G : SimpleGraph V) [DecidableRel G.Adj] :
    1857 * tau G + 70 * cDelta G ≤ 4949 * nu G :=
  cluster_lift (fun G' _ hnu => tuza_nonempty_cluster_bound G' hnu) G
