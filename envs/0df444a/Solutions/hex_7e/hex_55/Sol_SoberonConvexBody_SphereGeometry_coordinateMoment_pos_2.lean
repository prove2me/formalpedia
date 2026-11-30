-- Prove2me | solution 2 for SoberonConvexBody.SphereGeometry.coordinateMoment_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:41:17.688407+00:00
-- url     : https://prove2.me/submissions/d1ecaaf9-0ee0-4205-932a-2cccc98db5e4

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Theorems.hex_34.hex_04.Thm_SoberonConvexBody_SphereGeometry_absCoordinateProduct_nonneg
import Theorems.hex_ec.hex_37.Thm_SoberonConvexBody_SphereGeometry_integrable_absCoordinateProduct

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (I : Finset (Fin 4)) :
    0 < coordinateMoment I := by
  letI : sphereVolume.IsOpenPosMeasure := by
    unfold sphereVolume
    infer_instance
  have hc : Continuous (absCoordinateProduct I) := by
    unfold absCoordinateProduct
    fun_prop
  have hx : absCoordinateProduct I balancedPoint ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    norm_num [balancedPoint, PiLp.toLp_apply]
  exact integral_pos_of_integrable_nonneg_nonzero hc
    (integrable_absCoordinateProduct I)
    (absCoordinateProduct_nonneg I) hx
end SoberonConvexBody.SphereGeometry
