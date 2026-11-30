-- Prove2me | solution 1 for PeterfalviProblem.SL2.elemW_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:52:14.898846+00:00
-- url     : https://prove2.me/submissions/ee9a2e1d-4975-4226-9a48-72e3970c4821

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Theorems.hex_60.hex_51.Thm_PeterfalviProblem_SL2_elemW_mul_elemW

set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
open PeterfalviProblem.SL2
variable {F : Type*} [Field F]
variable [CharP F 2]
namespace PeterfalviProblem.SL2
theorem _root_.solution : (elemW (F := F))⁻¹ = elemW :=
  inv_eq_of_mul_eq_one_right elemW_mul_elemW
end PeterfalviProblem.SL2
