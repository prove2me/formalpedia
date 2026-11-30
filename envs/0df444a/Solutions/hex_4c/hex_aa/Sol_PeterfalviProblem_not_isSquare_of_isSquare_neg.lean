-- Prove2me | solution 1 for PeterfalviProblem.not_isSquare_of_isSquare_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:30:44.831983+00:00
-- url     : https://prove2.me/submissions/86c5e98a-8a19-473e-bd27-179526defaaa

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
import Definitions.hex_30.hex_6e.Def_PeterfalviProblem_Statement
import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits

set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ)
variable {p q}
namespace PeterfalviProblem
theorem _root_.solution {F : Type*} [Field F]
    (hneg1 : ¬IsSquare (-1 : F)) {a : F} (ha : a ≠ 0) (h : IsSquare (-a)) :
    ¬IsSquare a := by
  intro hsq
  refine hneg1 ?_
  rw [show (-1 : F) = -a * a⁻¹ by field_simp]
  exact h.mul hsq.inv
end PeterfalviProblem
