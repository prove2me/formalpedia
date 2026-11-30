-- Prove2me | solution 1 for NRR.ConvexSubbody.coe_to_set
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:56:35.107211+00:00
-- url     : https://prove2.me/submissions/f325b1ec-9fd7-44b6-84aa-ff8522ca6712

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
    (C : Set Plane) = (C.body : Set Plane) :=
  rfl
end NRR.ConvexSubbody
