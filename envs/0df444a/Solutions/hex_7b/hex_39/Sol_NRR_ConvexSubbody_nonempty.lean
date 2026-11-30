-- Prove2me | solution 1 for NRR.ConvexSubbody.nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:58:30.312055+00:00
-- url     : https://prove2.me/submissions/0ba19187-9a9d-42bf-b999-2b5ce84aa876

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
    (C.body : Set Plane).Nonempty :=
  C.body.nonempty'
end NRR.ConvexSubbody
