-- Prove2me | solution 1 for SoberonConvexBody.Tensors.diagonal_eigen_sum_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:57:50.594071+00:00
-- url     : https://prove2.me/submissions/fcfaaba1-ba6b-4a7c-8e0c-20e20d83c031

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
namespace SoberonConvexBody.Tensors
theorem _root_.solution
    (a b c lam : Real)
    (hs : a + b + c = 0)
    (h1 : (lam - 1) * a = 0)
    (h2 : (lam - 2) * b = 0)
    (h4 : (lam - 4) * c = 0) :
    a = 0 /\ b = 0 /\ c = 0 := by
  rcases mul_eq_zero.mp h1 with h1 | h1 <;>
    rcases mul_eq_zero.mp h2 with h2 | h2 <;>
    rcases mul_eq_zero.mp h4 with h4 | h4
  all_goals exact ⟨by linarith, by linarith, by linarith⟩
end SoberonConvexBody.Tensors
