-- Prove2me | solution 1 for PeterfalviProblem.Paley.powDiff_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:30:17.708293+00:00
-- url     : https://prove2.me/submissions/d759740c-f190-4501-a334-47bbde523114

import Mathlib.FieldTheory.Finite.Basic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
import Theorems.hex_db.hex_52.Thm_PeterfalviProblem_Paley_pow_injective_of_cube

set_option autoImplicit false
open PeterfalviProblem PeterfalviProblem.Paley
open Finset
variable {F : Type*} [Field F]
variable {E : ℕ}
namespace PeterfalviProblem.Paley
theorem _root_.solution (hcube : ∀ z : F, z ^ (E * E * E) = z) (a : F) : powDiff E a ≠ 0 := by
  intro h
  have hpow : (a + 1) ^ E = a ^ E := by
    have := sub_eq_zero.mp h
    exact this
  have := pow_injective_of_cube hcube hpow
  exact one_ne_zero (by linear_combination this)
end PeterfalviProblem.Paley
