-- Prove2me | solution 1 for NRR.ConvexSubbody.widthFunction_def
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:45:18.916281+00:00
-- url     : https://prove2.me/submissions/31d6450e-cd8a-403f-8ce9-1b5327099225

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity

set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution (C : ConvexSubbody K) (u : Plane) :
    C.widthFunction u = C.supportFunction u + C.supportFunction (-u) :=
  rfl
end NRR.ConvexSubbody
