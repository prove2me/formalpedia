-- Prove2me | solution 1 for SoberonConvexBody.Tensors.coordinateVector_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:32:32.25924+00:00
-- url     : https://prove2.me/submissions/7fdec09b-9c0c-428b-b8cb-a548898c8951

import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
namespace SoberonConvexBody.Tensors
theorem _root_.solution (i j : Fin 4) :
    coordinateVector i j = if j = i then (1 : Real) else 0 := by
  simp [coordinateVector, EuclideanSpace.single_apply, eq_comm]
end SoberonConvexBody.Tensors
