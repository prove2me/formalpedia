-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.contract_edge_coe_not_loop
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:20:41.448105+00:00
-- url     : https://prove2.me/submissions/c7d61301-3d6e-445c-bd28-c91b5f1a8bbc

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E Q : Type*} (G : LabeledMultigraph V E)
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution (F : Finset E)
    (e : (G.contractWithLoops F).NonLoopEdge) :
    ¬(G.contractWithLoops F).IsLoop e.1 :=
  e.2
end SquareMaximality.Multigraph.LabeledMultigraph
