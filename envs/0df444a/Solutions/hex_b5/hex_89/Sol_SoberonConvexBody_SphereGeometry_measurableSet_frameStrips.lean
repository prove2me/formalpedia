-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.measurableSet_frameStrips
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:24:30.638411+00:00
-- url     : https://prove2.me/submissions/dd8e8eda-ec19-43d7-94ce-f8bf669dd736

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
theorem _root_.solution (q : Fin 4 -> V) (h : Real) :
    MeasurableSet (frameStrips q h)  := by
  unfold SoberonConvexBody.SphereGeometry.frameStrips
  refine MeasurableSet.iUnion (fun i => ?_)
  exact (isClosed_le (by fun_prop) continuous_const).measurableSet

