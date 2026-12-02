-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_isLink
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:58:48.829423+00:00
-- url     : https://prove2.me/submissions/fab3a4f0-74e9-4994-852c-3ad91f0b954f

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
theorem _root_.solution (e : G.NonLoopEdge) (u v : V) :
    G.deleteLoops.IsLink e u v ↔ G.IsLink e.1 u v :=
  Iff.rfl
end SquareMaximality.Multigraph.LabeledMultigraph
