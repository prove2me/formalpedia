-- Prove2me | solution 1 for SoberonConvexBody.ShellBounds.measurable_ambientPolar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:51:46.4189+00:00
-- url     : https://prove2.me/submissions/6669aff0-f8a8-43f6-a877-0a80eebda67d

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
namespace SoberonConvexBody.ShellBounds
theorem _root_.solution : Measurable ambientPolar := by
  unfold ambientPolar
  fun_prop
end SoberonConvexBody.ShellBounds
