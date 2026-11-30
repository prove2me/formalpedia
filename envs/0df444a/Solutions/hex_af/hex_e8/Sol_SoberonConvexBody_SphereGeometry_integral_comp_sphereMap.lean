-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.integral_comp_sphereMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:00:37.978006+00:00
-- url     : https://prove2.me/submissions/1932748b-4b73-4a83-b085-defb3c0f9d50

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Theorems.hex_42.hex_d7.Thm_SoberonConvexBody_SphereGeometry_sphereMap_measurePreserving

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (e : V ≃ₗᵢ[Real] V) (f : UnitSphere -> Real) :
    (∫ u, f (sphereMap e u) ∂ sphereVolume) =
      ∫ u, f u ∂ sphereVolume := by
  exact (sphereMap_measurePreserving e).integral_comp
    (sphereMap e).measurableEmbedding f
end SoberonConvexBody.SphereGeometry
