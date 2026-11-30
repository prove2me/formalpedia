-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.polySet_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:38:02.864139+00:00
-- url     : https://prove2.me/submissions/a9bb24f7-e17a-4f11-9751-e323dee1b246

import Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Theorems.hex_2e.hex_ae.Thm_HumanVerification_CauchyCrofton_vtx_mem
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex


set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
variable (K : Body) (A : AngleSystem)
variable {K A}
namespace HumanVerification.CauchyCrofton
theorem _root_.solution (h0 : (0 : Point2) ∈ (K : Set Point2)) :
    polySet K A ⊆ (K : Set Point2) := by
  refine convexHull_min ?_ K.convex
  rintro x (rfl | ⟨j, rfl⟩)
  · exact h0
  · exact vtx_mem h0 _
end HumanVerification.CauchyCrofton
