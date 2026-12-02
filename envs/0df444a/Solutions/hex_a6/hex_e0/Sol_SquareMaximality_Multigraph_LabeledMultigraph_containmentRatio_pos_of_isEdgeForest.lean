-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.containmentRatio_pos_of_isEdgeForest
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:29:15.551468+00:00
-- url     : https://prove2.me/submissions/b3128d0d-d63a-42b3-947e-b7eb8bdd33f0

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Mathlib.Data.Real.Basic
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Theorems.hex_d5.hex_b4.Thm_SquareMaximality_Multigraph_LabeledMultigraph_containmentCount_pos_of_isEdgeForest

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable [Fintype V] [Fintype E]
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution
    (hG : 0 < G.spanningTreeCount) {F : Finset E}
    (hF : G.IsEdgeForest F) : 0 < G.containmentRatio F := by
  apply div_pos
  · exact_mod_cast G.containmentCount_pos_of_isEdgeForest hF
  · exact_mod_cast hG
end SquareMaximality.Multigraph.LabeledMultigraph
