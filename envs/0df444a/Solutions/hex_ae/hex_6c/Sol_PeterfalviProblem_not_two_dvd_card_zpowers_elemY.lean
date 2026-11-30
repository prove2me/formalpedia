-- Prove2me | solution 1 for PeterfalviProblem.not_two_dvd_card_zpowers_elemY
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:52:09.995089+00:00
-- url     : https://prove2.me/submissions/e1708559-02be-4e69-8293-c4a13785f82f

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Theorems.hex_4c.hex_6e.Thm_PeterfalviProblem_SL2_orderOf_elemY

set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
namespace PeterfalviProblem
theorem _root_.solution (q : ℕ) :
    ¬ 2 ∣ Nat.card (Subgroup.zpowers (SL2.elemY (F := GaloisField 2 q))) := by
  rw [Nat.card_zpowers, SL2.orderOf_elemY]
  decide
end PeterfalviProblem
