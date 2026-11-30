-- Prove2me | solution 1 for NRR.ConvexSubbody.inducing_toNonemptyCompacts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:36.158103+00:00
-- url     : https://prove2.me/submissions/28f07440-86a6-4357-ab1a-66eda491f033

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
import Theorems.hex_26.hex_fa.Thm_NRR_ConvexSubbody_isometry_toNonemptyCompacts

set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution :
    IsInducing (ConvexSubbody.toNonemptyCompacts (K := K)) :=
  isometry_toNonemptyCompacts.isEmbedding.toIsInducing
end NRR.ConvexSubbody
