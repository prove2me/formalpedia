-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.mapVertices_isLink
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:20:34.816035+00:00
-- url     : https://prove2.me/submissions/de1ca982-0ad3-468e-9dd7-e57bdb8f020e

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E Q : Type*} (G : LabeledMultigraph V E)
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution (q : V → Q) (e : E) (u v : V)
    (h : G.IsLink e u v) :
    (G.mapVertices q).IsLink e (q u) (q v) := by
  change Sym2.map q (G.ends e) = s(q u, q v)
  rw [h]
  exact Sym2.map_mk q u v
end SquareMaximality.Multigraph.LabeledMultigraph
