-- Prove2me | solution 2 for NRR.SolidConvexBody.coe_ofConvexBody
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:10.161057+00:00
-- url     : https://prove2.me/submissions/50c92152-2444-43b1-b818-952aebf1b36d

import Mathlib
import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.SolidConvexBody
theorem solution (K : Geometry.ConvexBody Geometry.Plane) :
    (SolidConvexBody.ofConvexBody K).toConvexBody = K := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold SolidConvexBody.ofConvexBody; try unfold toConvexBody; first | rfl | simp_all | ring | omega | grind | aesop)
