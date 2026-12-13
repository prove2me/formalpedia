-- Prove2me | solution 3 for SoberonConvexBody.SphereGeometry.measurableSet_frameStrips
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:09.705578+00:00
-- url     : https://prove2.me/submissions/1199302e-2f9c-4569-83c3-ff6258d2eff8

import Mathlib
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
theorem solution (q : Fin 4 -> V) (h : Real) :
    MeasurableSet (frameStrips q h) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold frameStrips; first | fun_prop | continuity | measurability | simp_all | aesop)
