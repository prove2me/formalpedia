-- Prove2me | solution 1 for NRR.ConvexSubbody.convex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:00:59.624535+00:00
-- url     : https://prove2.me/submissions/4a0e2ca2-8b12-4a3d-8e9b-4692f39dc885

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
    Convex ℝ (C.body : Set Plane) :=
  C.body.convex'
end NRR.ConvexSubbody
