-- Prove2me | solution 1 for NRR.ConvexSubbody.frontier_null
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:22:13.425974+00:00
-- url     : https://prove2.me/submissions/c33e5ed8-98df-4c3d-b18d-f4420acafd54

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_11.hex_e5.Def_NRR_BodySpace_BoundaryNull
import Theorems.hex_85.hex_d9.Thm_NRR_ConvexSubbody_convex
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex


set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution (C : ConvexSubbody K) :
    volume (frontier (C.body : Set Plane)) = 0 :=
  C.convex.addHaar_frontier volume
end NRR.ConvexSubbody
