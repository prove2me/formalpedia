-- Prove2me | solution 1 for NRR.SolidConvexBody.coe_ofConvexBody
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:56:15.498392+00:00
-- url     : https://prove2.me/submissions/dfa83f03-d9fe-415f-8601-5a02aa630cd3

import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody

set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.SolidConvexBody
namespace NRR.SolidConvexBody
theorem _root_.solution (K : Geometry.ConvexBody Geometry.Plane) :
    (SolidConvexBody.ofConvexBody K).toConvexBody = K := rfl
end NRR.SolidConvexBody
