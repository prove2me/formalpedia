-- Prove2me | solution 1 for SoberonConvexBody.Tensors.tensor_zero_cubic_residual
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:33:04.858563+00:00
-- url     : https://prove2.me/submissions/35b97a59-cec8-478c-a03f-a0ca4bc45112

import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Theorems.hex_41.hex_0f.Thm_SoberonConvexBody_Tensors_obstruction_eq_zero_iff
import Theorems.hex_fa.hex_04.Thm_SoberonConvexBody_Tensors_perturbed_cubic_residual_elimination


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
namespace SoberonConvexBody.Tensors
theorem _root_.solution (tau : Real) (q : Fin 4 -> E4)
    (hz : obstruction tau q = 0) :
    -2 * (q 1 0 * q 2 0 * localB q 3 +
          q 1 0 * q 3 0 * localB q 2 +
          q 2 0 * q 3 0 * localB q 1) + 3 * tau * localD q = 0 := by
  obtain ⟨h123, h023, h013, h012, _⟩ := (obstruction_eq_zero_iff tau q).mp hz
  have h := perturbed_cubic_residual_elimination tau q
  rw [h123, h023, h013, h012] at h
  unfold localB localD
  linear_combination -h
end SoberonConvexBody.Tensors
