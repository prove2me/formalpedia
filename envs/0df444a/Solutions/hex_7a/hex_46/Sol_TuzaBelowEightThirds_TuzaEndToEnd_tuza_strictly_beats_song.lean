-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.tuza_strictly_beats_song
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:48:15.76551+00:00
-- url     : https://prove2.me/submissions/d7d2be1e-482f-4e19-9fd8-2aab0f2e271e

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
import Theorems.hex_af.hex_61.Thm_TuzaBelowEightThirds_TuzaEndToEnd_tuza_cluster_bound

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem solution (G : SimpleGraph V) [DecidableRel G.Adj] :
    27 * tau G + cDelta G ≤ 72 * nu G ∧
    (1 ≤ nu G → 27 * tau G + cDelta G < 72 * nu G) := by
  have h := tuza_cluster_bound G
  constructor
  · omega
  · intro hnu; omega
