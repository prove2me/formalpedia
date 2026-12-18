-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.erdos_167_upstream_set_bootstrapped
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:53:53.726823+00:00
-- url     : https://prove2.me/submissions/09e57b8f-b0c7-4015-a691-f1ab557d32c9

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
import Definitions.hex_96.hex_3d.Def_TuzaBelowEightThirds_TuzaMain
import Theorems.hex_60.hex_7d.Thm_TuzaBelowEightThirds_TuzaEndToEnd_erdos_167_upstream_bootstrapped

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd

theorem solution {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ)
    (hpack : ∀ P : Finset (Finset V), UpstreamTrianglePackingSet G P → P.card ≤ k) :
    UpstreamCanBeMadeTriangleFree G (3062375 * k / 1149087) := by
  classical
  exact erdos_167_upstream_bootstrapped G k (fun P hP =>
    hpack P ((upstreamTrianglePackingSet_iff G P).mpr hP))
