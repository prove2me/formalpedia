-- Prove2me | solution 1 for SoberonConvexBody.BallReflection.measurable_single
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:55:04.903823+00:00
-- url     : https://prove2.me/submissions/2b7a0efd-7903-4ec6-aaf3-a73eefdc3345

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal
namespace SoberonConvexBody.BallReflection
theorem _root_.solution (a : E4) (t : Real) : Measurable (single a t) := by
  unfold single closedSign
  have hc : Continuous (fun x : E4 => inner ℝ x a - t) :=
    (continuous_id.inner continuous_const).sub continuous_const
  exact Measurable.ite (measurableSet_le measurable_const hc.measurable) measurable_const measurable_const
end SoberonConvexBody.BallReflection
