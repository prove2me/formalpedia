-- Prove2me | solution 1 for SoberonConvexBody.ShellBounds.measurableSet_radialSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:52:03.211706+00:00
-- url     : https://prove2.me/submissions/d68e0ff5-0e0e-470c-8a24-879e1b63851e

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Theorems.hex_0e.hex_41.Thm_SoberonConvexBody_ShellBounds_measurable_direction
import Theorems.hex_54.hex_b4.Thm_SoberonConvexBody_continuous_angularPerturbation


set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry
namespace SoberonConvexBody.ShellBounds
theorem _root_.solution (tau eps : Real) : MeasurableSet (radialSet tau eps) := by
  apply measurableSet_le (by fun_prop)
  exact measurable_const.add (measurable_const.mul
    ((continuous_angularPerturbation tau).measurable.comp measurable_direction))
end SoberonConvexBody.ShellBounds
