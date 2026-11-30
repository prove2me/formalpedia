-- Prove2me | solution 1 for NRR.ConvexSubbody.area_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:57:50.334808+00:00
-- url     : https://prove2.me/submissions/f6f44c6f-23fa-45ad-9748-5d636ecb0c64

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic

set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution (C : ConvexSubbody K) :
    0 ≤ C.area :=
  ENNReal.toReal_nonneg
end NRR.ConvexSubbody
