-- Prove2me | solution 2 for NRR.ConvexSubbody.body_carrier
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:18:36.917836+00:00
-- url     : https://prove2.me/submissions/33fc1024-529c-4fb5-978e-67736a5486a6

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
    (C.body : Set Plane) = (C.1 : Set Plane) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Plane; first | rfl | ring | abel | norm_num | simp_all | grind)
