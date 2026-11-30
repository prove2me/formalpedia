-- Prove2me | solution 1 for PeterfalviProblem.Paley.powDiffConjNeg_add_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:32:57.855638+00:00
-- url     : https://prove2.me/submissions/e35e1137-88fd-4829-91dd-17d1fdb78f5b

import Mathlib.FieldTheory.Finite.Basic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
import Theorems.hex_60.hex_b9.Thm_PeterfalviProblem_Paley_powDiff_ne_zero

set_option autoImplicit false
open PeterfalviProblem PeterfalviProblem.Paley
open Finset
variable {F : Type*} [Field F]
variable {E : ℕ}
namespace PeterfalviProblem.Paley
theorem _root_.solution (hcube : ∀ z : F, z ^ (E * E * E) = z) (a : F) :
    powDiffConjNeg E a + 1 = -a ^ E * (powDiff E a)⁻¹ := by
  have hw : powDiff E a ≠ 0 := powDiff_ne_zero hcube a
  rw [powDiffConjNeg]
  field_simp
  rw [powDiff]
  ring
end PeterfalviProblem.Paley
