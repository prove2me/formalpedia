-- Prove2me | solution 1 for NRR.ConvexSubbody.isClosed_fixedParent_nonemptyCompacts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:38.936205+00:00
-- url     : https://prove2.me/submissions/5fd878a3-4458-414c-8c64-ddaf1f625311

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_cb.hex_79.Def_NRR_BodySpace_Topology
import Theorems.hex_e3.hex_a7.Thm_NRR_ConvexSubbody_isCompact
import Theorems.hex_aa.hex_b6.Thm_NRR_Geometry_ConvexBody_isClosed
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact


set_option autoImplicit true
open MeasureTheory Metric TopologicalSpace Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution :
    IsClosed {C : TopologicalSpace.NonemptyCompacts Plane |
      (C : Set Plane) ⊆ (K : Set Plane)} :=
  TopologicalSpace.NonemptyCompacts.isClosed_subsets_of_isClosed K.isCompact.isClosed
end NRR.ConvexSubbody
