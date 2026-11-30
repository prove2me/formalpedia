-- Prove2me | solution 1 for PeterfalviProblem.SL2.upper_one_mul_upper_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:51:29.296747+00:00
-- url     : https://prove2.me/submissions/28b5ca1e-e7f0-4d38-a026-de7c419b43a3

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
theorem _root_.solution : upper (1 : F) * upper 1 = 1 := by
  rw [upper_mul_upper, CharTwo.add_self_eq_zero, upper_zero]
end PeterfalviProblem.SL2
