-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.character_mul_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:09:29.784938+00:00
-- url     : https://prove2.me/submissions/39695973-17e9-4be0-a63d-28aaf18dfb69

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Theorems.hex_10.hex_17.Thm_SoberonConvexBody_SphereGeometry_closedSign_mul_self

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (I : Finset (Fin 4)) (u : UnitSphere) :
    coordinateCharacter I u * (∏ i ∈ I, (u : V) i) =
      absCoordinateProduct I u := by
  unfold coordinateCharacter absCoordinateProduct
  rw [← Finset.prod_mul_distrib]
  simp_rw [closedSign_mul_self]
end SoberonConvexBody.SphereGeometry
