-- Prove2me | solution 1 for PeterfalviProblem.SL2.elemY_inv_conj_upper_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:52:03.797108+00:00
-- url     : https://prove2.me/submissions/b3b52a7a-4921-42d0-8e32-2ef677561f23

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Theorems.hex_bf.hex_06.Thm_PeterfalviProblem_SL2_coe_elemY_sq
import Theorems.hex_32.hex_a2.Thm_PeterfalviProblem_SL2_elemY_inv_eq_sq
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply



set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
open PeterfalviProblem.SL2
variable {F : Type*} [Field F]
variable [CharP F 2]
namespace PeterfalviProblem.SL2
theorem _root_.solution :
    (elemY (F := F))⁻¹ * upper (1 : F) * elemY = elemW := by
  apply Subtype.ext
  rw [elemY_inv_eq_sq, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, coe_elemY_sq,
    coe_upper, coe_elemY, coe_elemW, Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp [CharTwo.add_self_eq_zero]
end PeterfalviProblem.SL2
