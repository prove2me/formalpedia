-- Prove2me | solution 2 for SoberonConvexBody.SphereGeometry.continuous_quadraticSphere
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:42:49.546893+00:00
-- url     : https://prove2.me/submissions/9e161b08-efee-4cda-8042-0f38ed0f6d0b

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution (a : Real) (b : Fin 4 -> Real)
    (m : Fin 4 -> Fin 4 -> Real) : Continuous (quadraticSphere a b m) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold quadraticSphere; first | fun_prop | continuity | measurability | simp_all | aesop)
