-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.connected_iff_toSimpleGraph_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:03:18.358864+00:00
-- url     : https://prove2.me/submissions/3caf9b49-ff7a-47b0-b820-72adac3e43e3

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution :
    G.Connected ↔ G.toSimpleGraph.Connected :=
  Iff.rfl
end SquareMaximality.Multigraph.LabeledMultigraph
