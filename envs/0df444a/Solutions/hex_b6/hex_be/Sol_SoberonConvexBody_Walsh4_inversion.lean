-- Prove2me | solution 1 for SoberonConvexBody.Walsh4.inversion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:00:38.450497+00:00
-- url     : https://prove2.me/submissions/598d6263-a51c-4613-ab92-819379510b1f

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
import Theorems.hex_c1.hex_20.Thm_SoberonConvexBody_Walsh4_char_orthogonality
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SoberonConvexBody.Walsh4
theorem _root_.solution (m : Pattern → ℝ) (s : Pattern) :
    m s = (1 / 16 : ℝ) * ∑ I : Index, char I s * transform m I := by
  classical
  symm
  unfold transform
  calc
    (1 / 16 : ℝ) * ∑ I : Index, char I s * (∑ t : Pattern, char I t * m t)
        = (1 / 16 : ℝ) * ∑ t : Pattern,
            (∑ I : Index, char I s * char I t) * m t := by
              congr 1
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl
              intro t _
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro I _
              ring
    _ = (1 / 16 : ℝ) * ∑ t : Pattern,
          (if s = t then 16 else 0) * m t := by
            congr 1
            apply Finset.sum_congr rfl
            intro t _
            rw [char_orthogonality]
    _ = m s := by
          simp
end SoberonConvexBody.Walsh4
