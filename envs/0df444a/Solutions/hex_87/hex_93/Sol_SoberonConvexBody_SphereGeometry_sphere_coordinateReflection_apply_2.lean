-- Prove2me | solution 2 for SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:11.490286+00:00
-- url     : https://prove2.me/submissions/0bb92001-0fe8-4117-ad2c-87a355c91051

import Mathlib
import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
theorem solution
    (i j : Fin 4) (u : UnitSphere) :
    (sphereMap (coordinateReflection i) u : V) j =
      if j = i then -(u : V) j else (u : V) j := by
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
