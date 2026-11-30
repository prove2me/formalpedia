-- Prove2me | solution 1 for SoberonConvexBody.Tensors.standardFrame_mem_tensorIdentityNeighborhood
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:36:24.838915+00:00
-- url     : https://prove2.me/submissions/e9d4512c-0a31-4919-aba8-18be4fe7678a

import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero


attribute [local simp] SoberonConvexBody.Tensors.coordinateVector_apply

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
namespace SoberonConvexBody.Tensors
theorem _root_.solution :
    standardFrame ∈ tensorIdentityNeighborhood := by
  norm_num [tensorIdentityNeighborhood, localB, localD, localE,
    localV1, localV2, localV3, localW, standardFrame, mForm, C,
    coordinateVector_apply, Fin.ext_iff]
end SoberonConvexBody.Tensors
