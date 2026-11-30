-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.WidthContinuousFamily.of_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:48:43.811592+00:00
-- url     : https://prove2.me/submissions/ef996a17-c02d-4a9c-8e01-977451f2d779

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_f9.hex_28.Thm_NRR_Geometry_ConvexBody_SupportFunctionContinuousFamily_of_continuous
import Theorems.hex_f2.hex_24.Thm_NRR_Geometry_ConvexBody_WidthContinuousFamily_of_support


set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace NRR.Geometry.ConvexBody
namespace WidthContinuousFamily
theorem _root_.solution
    {α : Type*} [TopologicalSpace α] {K : α → ConvexBody E}
    (hK : Continuous K) :
    WidthContinuousFamily K :=
  WidthContinuousFamily.of_support (SupportFunctionContinuousFamily.of_continuous hK)
end WidthContinuousFamily
end NRR.Geometry.ConvexBody
