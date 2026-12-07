-- Prove2me | solution 2 for NRR.BodySpace.toGeometryConvexBody_full
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:09:55.944236+00:00
-- url     : https://prove2.me/submissions/3497de27-04d7-43a3-ae68-d5102f671674

import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_7c.hex_3c.Def_NRR_BodySpace_FullBody
set_option autoImplicit true
open NRR
open Geometry
open NRR.BodySpace
theorem solution
    (K : Geometry.ConvexBody Plane) (hK : 0 < K.area) :
    (full K).toGeometryConvexBody hK = K := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
