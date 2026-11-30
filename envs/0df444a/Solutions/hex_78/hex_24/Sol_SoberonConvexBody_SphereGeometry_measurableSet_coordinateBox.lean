-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.measurableSet_coordinateBox
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:24:29.935435+00:00
-- url     : https://prove2.me/submissions/043a4b3a-cd28-4ba7-8120-ba0410d09c06

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
theorem _root_.solution (i : Fin 4) (h : Real) :
    MeasurableSet (coordinateBox i h)  := by
  unfold SoberonConvexBody.SphereGeometry.coordinateBox
  rw [Set.setOf_forall]
  refine MeasurableSet.iInter (fun j => ?_)
  exact (isClosed_le (by fun_prop) continuous_const).measurableSet

