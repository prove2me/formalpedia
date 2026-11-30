-- Prove2me | solution 1 for PeterfalviProblem.Paley.powDiffConj_add_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:32:57.296228+00:00
-- url     : https://prove2.me/submissions/ed0ef588-084b-4220-9176-7ea0a6bceb46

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
    powDiffConj E a + 1 = (a + 1) ^ E * (powDiff E a)⁻¹ := by
  have hw : powDiff E a ≠ 0 := powDiff_ne_zero hcube a
  rw [powDiffConj]
  field_simp
  rw [powDiff]
  ring
end PeterfalviProblem.Paley
