-- Prove2me | solution 1 for PeterfalviProblem.not_isSquare_neg_one_galois
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:33:43.890101+00:00
-- url     : https://prove2.me/submissions/7e7cebee-c336-4c85-84df-5fc4b2dda86c

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
import Definitions.hex_30.hex_6e.Def_PeterfalviProblem_Statement
import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits
import Theorems.hex_32.hex_7c.Thm_PeterfalviProblem_card_galoisField_three_mod_four
import Theorems.hex_0c.hex_f7.Thm_PeterfalviProblem_Paley_not_isSquare_neg_one


set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ)
variable {p q}
namespace PeterfalviProblem
theorem _root_.solution [Fact p.Prime] (hp : p = 3) (hq0 : q ≠ 0) (hqodd : Odd q) :
    ¬IsSquare (-1 : GaloisField p q) := by
  subst hp
  let : Fintype (GaloisField 3 q) := Fintype.ofFinite _
  have hchar2 : ringChar (GaloisField 3 q) ≠ 2 := by
    rw [ringChar.eq (GaloisField 3 q) 3]
    norm_num
  exact Paley.not_isSquare_neg_one hchar2 (card_galoisField_three_mod_four hq0 hqodd)
end PeterfalviProblem
