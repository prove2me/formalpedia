-- Prove2me | solution 1 for NRR.ConvexSubbody.area_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:18:18.116198+00:00
-- url     : https://prove2.me/submissions/75f87c85-5f7b-4eeb-a013-d93874e9e413

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Theorems.hex_e3.hex_a7.Thm_NRR_ConvexSubbody_isCompact
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact


set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution (C : ConvexSubbody K) :
    volume (C.body : Set Plane) < ⊤ :=
  C.isCompact.measure_lt_top
end NRR.ConvexSubbody
