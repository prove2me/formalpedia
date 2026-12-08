-- Prove2me | solution 3 for QEC.Coding.LiftedProduct.firstRestriction_firstZeroExtension
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:21:09.336588+00:00
-- url     : https://prove2.me/submissions/fd0e706c-79ef-414e-b5f5-b4209ef91437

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
    (firstRestriction D).comp (firstZeroExtension D) = LinearMap.id := by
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
  | (try unfold firstRestriction; try unfold comp; try unfold firstZeroExtension; first | rfl | ring | abel | norm_num | simp_all | grind)
