-- Prove2me | solution 2 for NRR.ConvexSubbody.coe_to_set
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:57.801236+00:00
-- url     : https://prove2.me/submissions/e261a38f-a6b5-454b-bdda-8128a3be3228

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
theorem solution (C : ConvexSubbody K) :
    (C : Set Plane) = (C.body : Set Plane) := by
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
  | (try unfold Plane; first | rfl | simp_all | ring | omega | grind | aesop)
