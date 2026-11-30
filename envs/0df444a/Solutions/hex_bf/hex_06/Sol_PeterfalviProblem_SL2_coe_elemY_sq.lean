-- Prove2me | solution 1 for PeterfalviProblem.SL2.coe_elemY_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:32:04.215+00:00
-- url     : https://prove2.me/submissions/c3846680-81ec-4ce1-a6eb-0df96252a902

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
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
    ((elemY (F := F) ^ 2 : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      !![1, 1; 1, 0] := by
  rw [sq, SpecialLinearGroup.coe_mul, coe_elemY, Matrix.mul_fin_two]
  simp [CharTwo.add_self_eq_zero]
end PeterfalviProblem.SL2
