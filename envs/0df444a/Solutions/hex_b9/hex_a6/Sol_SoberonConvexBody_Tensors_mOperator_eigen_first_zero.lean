-- Prove2me | solution 1 for SoberonConvexBody.Tensors.mOperator_eigen_first_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:33:35.768137+00:00
-- url     : https://prove2.me/submissions/a9e22cb8-a0d6-453c-acca-26cdf06c0105

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Theorems.hex_7a.hex_a3.Thm_SoberonConvexBody_Tensors_diagonal_eigen_sum_zero
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
theorem _root_.solution
    (x : E4) (lam : Real) (hx : x 0 = 0)
    (he : mOperator x = lam • x) : x = 0 := by
  have e0 := congrArg (fun v : E4 => v 0) he
  have e1 := congrArg (fun v : E4 => v 1) he
  have e2 := congrArg (fun v : E4 => v 2) he
  have e3 := congrArg (fun v : E4 => v 3) he
  simp [mOperator, PiLp.toLp_apply, hx] at e0 e1 e2 e3
  have h1 : (lam - 1) * x 1 = 0 := by nlinarith [e1]
  have h2 : (lam - 2) * x 2 = 0 := by rcases e2 with rfl | hz2 <;> [ring; simp [hz2]]
  have h4 : (lam - 4) * x 3 = 0 := by rcases e3 with rfl | hz3 <;> [ring; simp [hz3]]
  obtain ⟨hz1, hz2, hz3⟩ :=
    diagonal_eigen_sum_zero (x 1) (x 2) (x 3) lam e0 h1 h2 h4
  ext i
  fin_cases i <;> simp [hx, hz1, hz2, hz3]
end SoberonConvexBody.Tensors
