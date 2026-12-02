-- Prove2me | solution 1 for SquareMaximality.Dual.CanonicalForestEvents.blockForest
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:31:30.378218+00:00
-- url     : https://prove2.me/submissions/679040ef-c413-4bac-ac40-060538750d7f

import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Theorems.hex_07.hex_6f.Thm_SquareMaximality_Dual_CanonicalForestEvents_block_subset_union
import Theorems.hex_18.hex_93.Thm_SquareMaximality_Multigraph_LabeledMultigraph_isEdgeForest_mono


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open SquareMaximality.Dual.CanonicalForestEvents
variable {A : Finset Point} {R S : ℕ}
namespace SquareMaximality.Dual.CanonicalForestEvents
theorem _root_.solution (d : CanonicalForestEvents A R S) (i) :
    (rectangleDual (R + 1) (S + 1)).IsEdgeForest (d.block i) :=
  (rectangleDual (R + 1) (S + 1)).isEdgeForest_mono
    d.unionForest (d.block_subset_union i)
end SquareMaximality.Dual.CanonicalForestEvents
