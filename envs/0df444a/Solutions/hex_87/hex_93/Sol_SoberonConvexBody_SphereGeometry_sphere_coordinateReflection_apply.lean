-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:02:24.851141+00:00
-- url     : https://prove2.me/submissions/02da2541-f0bd-4edb-86e7-9c169b80f5d7

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution
    (i j : Fin 4) (u : UnitSphere) :
    (sphereMap (coordinateReflection i) u : V) j =
      if j = i then -(u : V) j else (u : V) j := rfl
end SoberonConvexBody.SphereGeometry
