-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.area_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:04:17.173237+00:00
-- url     : https://prove2.me/submissions/ee7b389b-620c-49db-a6f7-8c6a4c557d48

import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody

set_option autoImplicit true
open MeasureTheory
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open MeasureTheory
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody Plane) : 0 ≤ K.area :=
  ENNReal.toReal_nonneg
end NRR.Geometry.ConvexBody
