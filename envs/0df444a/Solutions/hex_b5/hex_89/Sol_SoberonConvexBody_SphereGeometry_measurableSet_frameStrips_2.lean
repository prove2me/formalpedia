-- Prove2me | solution 2 for SoberonConvexBody.SphereGeometry.measurableSet_frameStrips
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:14:10.822878+00:00
-- url     : https://prove2.me/submissions/4c48146f-03cc-4767-bb40-09fda4db7bd5

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (q : Fin 4 -> V) (h : Real) :
    MeasurableSet (frameStrips q h) := by
  apply MeasurableSet.iUnion
  intro i
  exact measurableSet_le (by fun_prop) measurable_const
end SoberonConvexBody.SphereGeometry
