-- Prove2me | solution 1 for PeterfalviProblem.SL2.orderOf_elemY
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:51:32.654307+00:00
-- url     : https://prove2.me/submissions/448293e6-9357-4cb9-bf28-518a6d53e8db

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Theorems.hex_bf.hex_1e.Thm_PeterfalviProblem_SL2_elemY_pow_three
import Theorems.hex_37.hex_f5.Thm_PeterfalviProblem_SL2_elemY_ne_one

set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
open PeterfalviProblem.SL2
variable {F : Type*} [Field F]
variable [CharP F 2]
namespace PeterfalviProblem.SL2
theorem _root_.solution : orderOf (elemY (F := F)) = 3 :=
  orderOf_eq_prime elemY_pow_three elemY_ne_one
end PeterfalviProblem.SL2
