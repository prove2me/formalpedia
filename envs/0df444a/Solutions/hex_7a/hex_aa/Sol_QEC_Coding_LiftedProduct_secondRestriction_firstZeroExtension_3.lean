-- Prove2me | solution 3 for QEC.Coding.LiftedProduct.secondRestriction_firstZeroExtension
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:21:06.975483+00:00
-- url     : https://prove2.me/submissions/9cbc0572-b846-49dd-855b-8128ceaff064

import Definitions.hex_b9.hex_a8.Def_QEC_Coding_QLDPC_SourceValidity
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_ad.hex_90.Def_QEC_Coding_ExpanderCodes_LiftedProduct
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.LiftedProduct
universe u v
theorem solution
    {F G aRow aCol bRow bCol : Type*} [Semiring F]
    (D : Data F G aRow aCol bRow bCol) :
    (secondRestriction D).comp (firstZeroExtension D) = 0 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold secondRestriction; try unfold comp; try unfold firstZeroExtension; first | rfl | ring | abel | norm_num | simp_all | grind)
