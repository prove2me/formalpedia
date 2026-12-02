-- Prove2me | solution 1 for SquareMaximality.Dual.canonicalFactorEstimates_of_forestEvents
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:39:40.77758+00:00
-- url     : https://prove2.me/submissions/a10c4a54-bcd6-422f-90eb-ac2d837809ae

import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Theorems.hex_09.hex_7b.Thm_SquareMaximality_Dual_CanonicalForestEvents_log_component_product

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution
    {κ : ℝ} {A : Finset Point} {R S : ℕ}
    (hconn : (inducedGrid A).Connected)
    (d : CanonicalForestEvents A R S)
    (hneg : (rectangleDual (R + 1) (S + 1)).ForestBlockNegativeCorrelation)
    (b : CanonicalFactorBounds κ A R S) :
    Boundary.CanonicalFactorEstimates κ A R S where
  componentProduct := d.log_component_product hconn hneg
  boundaryFactor := b.boundary
  interiorFactor := b.interior
end SquareMaximality.Dual
