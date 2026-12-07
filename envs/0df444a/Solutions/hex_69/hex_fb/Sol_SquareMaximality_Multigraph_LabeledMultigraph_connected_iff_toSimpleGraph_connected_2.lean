-- Prove2me | solution 2 for SquareMaximality.Multigraph.LabeledMultigraph.connected_iff_toSimpleGraph_connected
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:42:12.093376+00:00
-- url     : https://prove2.me/submissions/60d1fdd7-22dc-40e2-89ea-f1d9807d0e26

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}
theorem solution :
    G.Connected ↔ G.toSimpleGraph.Connected := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
