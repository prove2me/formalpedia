-- Prove2me | solution 1 for SoberonConvexBody.Tensors.tensor_zero_quartic_residual
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:33:06.05075+00:00
-- url     : https://prove2.me/submissions/b5935ea9-58b9-462d-bf9f-caf67ca91bab

import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Theorems.hex_41.hex_0f.Thm_SoberonConvexBody_Tensors_obstruction_eq_zero_iff


set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
namespace SoberonConvexBody.Tensors
theorem _root_.solution (tau : Real) (q : Fin 4 -> E4)
    (hz : obstruction tau q = 0) :
    -2 * (localB q 2 * localB q 3 * q 1 0 +
          localB q 1 * localB q 3 * q 2 0 +
          localB q 1 * localB q 2 * q 3 0) -
      q 0 0 * (q 1 0 * q 2 0 * localB q 3 +
        q 1 0 * q 3 0 * localB q 2 + q 2 0 * q 3 0 * localB q 1) +
      3 * (q 0 0)^2 * q 1 0 * q 2 0 * q 3 0 -
      3 * tau * localE q = 0 := by
  obtain ⟨_, h023, h013, h012, hB⟩ := (obstruction_eq_zero_iff tau q).mp hz
  have hId :
      3 * q 0 0 * B (q 0) (q 1) (q 2) (q 3) =
      3 * (localB q 1 + q 0 0 * q 1 0) * A tau (q 0) (q 2) (q 3) +
      3 * (localB q 2 + q 0 0 * q 2 0) * A tau (q 0) (q 1) (q 3) +
      3 * (localB q 3 + q 0 0 * q 3 0) * A tau (q 0) (q 1) (q 2) -
      2 * (localB q 2 * localB q 3 * q 1 0 +
          localB q 1 * localB q 3 * q 2 0 +
          localB q 1 * localB q 2 * q 3 0) -
      q 0 0 * (q 1 0 * q 2 0 * localB q 3 +
        q 1 0 * q 3 0 * localB q 2 + q 2 0 * q 3 0 * localB q 1) +
      3 * (q 0 0)^2 * q 1 0 * q 2 0 * q 3 0 -
      3 * tau * localE q := by
    unfold localE localB A A0 B nForm
    ring
  rw [hB, h023, h013, h012] at hId
  linear_combination -hId
end SoberonConvexBody.Tensors
