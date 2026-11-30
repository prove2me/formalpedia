-- Prove2me | solution 1 for PeterfalviProblem.SL2.elemY_pow_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:42:31.71021+00:00
-- url     : https://prove2.me/submissions/d7d0163a-f1cd-4b25-9726-271ec55cc372

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Theorems.hex_bf.hex_06.Thm_PeterfalviProblem_SL2_coe_elemY_sq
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
theorem _root_.solution : (elemY (F := F)) ^ 3 = 1 := by
  apply Subtype.ext
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, SpecialLinearGroup.coe_mul, coe_elemY_sq,
    coe_elemY, SpecialLinearGroup.coe_one, Matrix.mul_fin_two, Matrix.one_fin_two]
  simp [CharTwo.add_self_eq_zero]
end PeterfalviProblem.SL2
