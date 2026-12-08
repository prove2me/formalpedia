-- Prove2me | solution 2 for SoberonConvexBody.ShellBounds.measurable_ambientPolar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:08.665617+00:00
-- url     : https://prove2.me/submissions/02c3a66a-e7e6-4e51-8e6f-6adaace1e8b1

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry
theorem solution : Measurable ambientPolar := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold ambientPolar; first | fun_prop | continuity | measurability | simp_all | aesop)
