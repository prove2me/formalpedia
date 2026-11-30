-- Prove2me | solution 1 for HsVirial.cycleEdgeFinset_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:18:40.233601+00:00
-- url     : https://prove2.me/submissions/559fccbf-79c8-47ba-a1ba-64c9c30d246b

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V]
namespace HsVirial
theorem _root_.solution {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) : (cycleEdgeFinset c).Nonempty := by
  change c.edges.toFinset.Nonempty
  rw [List.toFinset_nonempty_iff]
  exact Walk.edges_eq_nil.not.mpr hc.not_nil
end HsVirial
