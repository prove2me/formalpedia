-- Prove2me | solution 1 for NRR.ConvexSubbody.continuous_width
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:57:37.429561+00:00
-- url     : https://prove2.me/submissions/1bc294a1-a9b6-41d3-b5ed-17732aa956c8

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_78.hex_10.Thm_NRR_ConvexSubbody_continuous_supportFunction
import Theorems.hex_e7.hex_d9.Thm_NRR_Geometry_ConvexBody_continuous_supportFunction


set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution :
    Continuous fun z : ConvexSubbody K × Plane => z.1.widthFunction z.2 := by
  have hneg : Continuous fun z : ConvexSubbody K × Plane => z.1.supportFunction (-z.2) :=
    continuous_supportFunction.comp (continuous_fst.prodMk (continuous_neg.comp continuous_snd))
  exact continuous_supportFunction.add hneg
end NRR.ConvexSubbody
