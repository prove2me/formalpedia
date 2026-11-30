-- Prove2me | solution 1 for NRR.ConvexSubbody.norm_indicator_le_parent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:17:25.564126+00:00
-- url     : https://prove2.me/submissions/502e9c5d-ef50-45f4-bd8f-6df3cd5c13cb

import Mathlib
import Definitions.hex_11.hex_e5.Def_NRR_BodySpace_BoundaryNull
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
import Definitions.hex_bc.hex_98.Def_NRR_BodySpace_AreaContinuity
import Theorems.hex_f1.hex_db.Thm_NRR_ConvexSubbody_subset_parent


set_option autoImplicit true
open MeasureTheory
open Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution (C : ConvexSubbody K) (x : Plane) :
    ‖(C.body : Set Plane).indicator (fun _ => (1 : ℝ)) x‖
      ≤ (K : Set Plane).indicator (fun _ => (1 : ℝ)) x := by
  rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
  exact Set.indicator_le_indicator_of_subset C.subset_parent (fun _ => zero_le_one) x
end NRR.ConvexSubbody
