-- Prove2me | solution 3 for SoberonConvexBody.SphereGeometry.measurableSet_coordinateBox
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:09.293186+00:00
-- url     : https://prove2.me/submissions/935be304-5d88-4f43-93db-f0cf1810c596

import Mathlib
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
theorem solution (i : Fin 4) (h : Real) :
    MeasurableSet (coordinateBox i h) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold coordinateBox; first | fun_prop | continuity | measurability | simp_all | aesop)
