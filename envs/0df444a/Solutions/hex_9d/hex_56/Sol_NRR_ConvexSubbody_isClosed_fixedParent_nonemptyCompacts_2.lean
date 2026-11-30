-- Prove2me | solution 2 for NRR.ConvexSubbody.isClosed_fixedParent_nonemptyCompacts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T09:17:59.120822+00:00
-- url     : https://prove2.me/submissions/4130dbb0-5861-4c90-b04d-2df83b0f35ad

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem solution :
    IsClosed {C : TopologicalSpace.NonemptyCompacts Plane |
      (C : Set Plane) ⊆ (K : Set Plane)} := by
  have hK : IsClosed (K : Set Plane) := K.isCompact'.isClosed
  exact TopologicalSpace.NonemptyCompacts.isClosed_subsets_of_isClosed hK

