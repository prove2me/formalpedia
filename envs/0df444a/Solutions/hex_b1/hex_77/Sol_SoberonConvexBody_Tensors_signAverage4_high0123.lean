-- Prove2me | solution 1 for SoberonConvexBody.Tensors.signAverage4_high0123
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:04:07.948613+00:00
-- url     : https://prove2.me/submissions/35db89d2-458e-40f7-937c-964e66cf7763

import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Theorems.hex_75.hex_74.Thm_SoberonConvexBody_Tensors_A_add_1
import Theorems.hex_0f.hex_ed.Thm_SoberonConvexBody_Tensors_A_add_2
import Theorems.hex_96.hex_a4.Thm_SoberonConvexBody_Tensors_A_add_3
import Theorems.hex_1c.hex_4f.Thm_SoberonConvexBody_Tensors_A_smul_1
import Theorems.hex_b9.hex_15.Thm_SoberonConvexBody_Tensors_A_smul_2
import Theorems.hex_c4.hex_6e.Thm_SoberonConvexBody_Tensors_A_smul_3
import Theorems.hex_1c.hex_27.Thm_SoberonConvexBody_Tensors_A_swap_12
import Theorems.hex_9e.hex_a3.Thm_SoberonConvexBody_Tensors_A_swap_23
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_54.hex_b2.Thm_SoberonConvexBody_Tensors_B_add_1
import Theorems.hex_8e.hex_68.Thm_SoberonConvexBody_Tensors_B_add_2
import Theorems.hex_e1.hex_2b.Thm_SoberonConvexBody_Tensors_B_add_3
import Theorems.hex_5a.hex_f8.Thm_SoberonConvexBody_Tensors_B_add_4
import Theorems.hex_ab.hex_a3.Thm_SoberonConvexBody_Tensors_B_smul_1
import Theorems.hex_90.hex_36.Thm_SoberonConvexBody_Tensors_B_smul_2
import Theorems.hex_1f.hex_24.Thm_SoberonConvexBody_Tensors_B_smul_3
import Theorems.hex_02.hex_d3.Thm_SoberonConvexBody_Tensors_B_smul_4
import Theorems.hex_a4.hex_3a.Thm_SoberonConvexBody_Tensors_B_swap_12
import Theorems.hex_4e.hex_f5.Thm_SoberonConvexBody_Tensors_B_swap_23
import Theorems.hex_60.hex_83.Thm_SoberonConvexBody_Tensors_B_swap_34
attribute [local simp] SoberonConvexBody.Tensors.A_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Tensors
theorem _root_.solution (tau : Real) (q : Fin 4 -> E4)
    (a b c d : Real) :
    signAverage4 (fun s0 s1 s2 s3 =>
      (s0 * s1 * s2 * s3) * tensorPolynomial tau
        (linearCombination4 q (s0 * a) (s1 * b) (s2 * c) (s3 * d))) =
      24 * (a * b * c * d) * B (q 0) (q 1) (q 2) (q 3) := by
  simp (config := { maxSteps := 1000000 }) only [
    signAverage4, twoSigns, tensorPolynomial, linearCombination4, A_add_1,
    A_add_2, A_add_3, A_smul_1, A_smul_2, A_smul_3,
    A_swap_12, A_swap_23, B_add_1, B_add_2, B_add_3,
    B_add_4, B_smul_1, B_smul_2, B_smul_3, B_smul_4,
    B_swap_12, B_swap_23, B_swap_34]
  ring
end SoberonConvexBody.Tensors
