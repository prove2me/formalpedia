-- Prove2me | solution 1 for PeterfalviProblem.SL2.elemW_mul_elemW
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:51:27.552366+00:00
-- url     : https://prove2.me/submissions/90c975f2-7f85-4abc-9e71-174693a64f77

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example

set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
open PeterfalviProblem.SL2
variable {F : Type*} [Field F]
variable [CharP F 2]
namespace PeterfalviProblem.SL2
theorem _root_.solution : (elemW (F := F)) * elemW = 1 := by
  apply Subtype.ext
  rw [SpecialLinearGroup.coe_mul, coe_elemW, SpecialLinearGroup.coe_one, Matrix.mul_fin_two,
    Matrix.one_fin_two]
  norm_num
end PeterfalviProblem.SL2
