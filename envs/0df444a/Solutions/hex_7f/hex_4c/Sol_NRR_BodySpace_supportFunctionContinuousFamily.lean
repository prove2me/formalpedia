-- Prove2me | solution 1 for NRR.BodySpace.supportFunctionContinuousFamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:51:40.525081+00:00
-- url     : https://prove2.me/submissions/3487e36e-1b5c-4189-b0ea-ca5165d21f9f

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_f9.hex_28.Thm_NRR_Geometry_ConvexBody_SupportFunctionContinuousFamily_of_continuous
import Theorems.hex_4f.hex_b2.Thm_NRR_Geometry_ConvexBody_WidthContinuousFamily_of_continuous
import Theorems.hex_18.hex_c0.Thm_NRR_BodySpace_continuous_toGeometryConvexBody


set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace NRR.BodySpace
theorem _root_.solution
    (hA : 0 < A) :
    Geometry.ConvexBody.SupportFunctionContinuousFamily
      (fun C : BodySpace K A => C.toGeometryConvexBody hA) :=
  Geometry.ConvexBody.SupportFunctionContinuousFamily.of_continuous
    (BodySpace.continuous_toGeometryConvexBody hA)
end NRR.BodySpace
