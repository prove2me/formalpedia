-- Prove2me | solution 1 for NRR.ConvexSubbody.inner_image_bddAbove
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:45:52.125282+00:00
-- url     : https://prove2.me/submissions/bcfda1eb-07f7-4feb-8945-1234aa676c3e

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_e3.hex_a7.Thm_NRR_ConvexSubbody_isCompact
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact


set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution (C : ConvexSubbody K) (u : Plane) :
    BddAbove ((fun x : Plane => (inner ℝ x u : ℝ)) '' (C.body : Set Plane)) :=
  C.isCompact.bddAbove_image (by fun_prop)
end NRR.ConvexSubbody
