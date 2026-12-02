-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.contractWithLoops_ends
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:20:37.521566+00:00
-- url     : https://prove2.me/submissions/bf2ee9e1-de41-473e-b77a-5fa7a9d7a1b0

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E Q : Type*} (G : LabeledMultigraph V E)
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution (F : Finset E) (e : E) :
    (G.contractWithLoops F).ends e = Sym2.map (G.contractionMap F) (G.ends e) :=
  rfl
end SquareMaximality.Multigraph.LabeledMultigraph
