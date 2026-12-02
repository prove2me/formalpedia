-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.toSimpleGraph_adj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:58.039485+00:00
-- url     : https://prove2.me/submissions/80a3704c-a7d5-4510-95c9-e6d0a69fe231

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
theorem _root_.solution (u v : V) :
    G.toSimpleGraph.Adj u v ↔ u ≠ v ∧ ∃ e, G.IsLink e u v :=
  Iff.rfl
end SquareMaximality.Multigraph.LabeledMultigraph
