-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.continuous_quadraticSphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:53:52.040135+00:00
-- url     : https://prove2.me/submissions/ab094637-dc8f-4b3e-874f-d6930901feeb

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (a : Real) (b : Fin 4 -> Real)
    (m : Fin 4 -> Fin 4 -> Real) : Continuous (quadraticSphere a b m) := by
  unfold quadraticSphere
  fun_prop
end SoberonConvexBody.SphereGeometry
