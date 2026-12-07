-- Prove2me | solution 2 for SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_isLink
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:03:28.462878+00:00
-- url     : https://prove2.me/submissions/63e2422e-023a-40ee-b5de-22032e1567cc

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}
theorem solution (e : G.NonLoopEdge) (u v : V) :
    G.deleteLoops.IsLink e u v ↔ G.IsLink e.1 u v := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
