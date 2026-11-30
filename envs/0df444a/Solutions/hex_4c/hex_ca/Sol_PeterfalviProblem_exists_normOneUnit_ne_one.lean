-- Prove2me | solution 1 for PeterfalviProblem.exists_normOneUnit_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:46:35.472319+00:00
-- url     : https://prove2.me/submissions/81cca6c8-4ede-4197-be6b-c6306557772e

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
import Definitions.hex_30.hex_6e.Def_PeterfalviProblem_Statement
import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits
import Theorems.hex_3c.hex_21.Thm_PeterfalviProblem_normOneUnits_card_gt_one

set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ)
namespace PeterfalviProblem
theorem _root_.solution [Fact p.Prime] (hq : 1 < q) :
    ∃ u : normOneUnits p q, u ≠ 1 := by
  have : Nontrivial (normOneUnits p q) :=
    Finite.one_lt_card_iff_nontrivial.mp (normOneUnits_card_gt_one p q hq)
  exact exists_ne 1
end PeterfalviProblem
