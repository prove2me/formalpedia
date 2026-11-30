-- Prove2me | solution 1 for NRR.ConvexSubbody.body_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:56:55.112595+00:00
-- url     : https://prove2.me/submissions/78e80fe6-7930-4f1a-a42a-e9afc5e65daa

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
    (C.body : Set Plane) = (C.1 : Set Plane) :=
  rfl
end NRR.ConvexSubbody
