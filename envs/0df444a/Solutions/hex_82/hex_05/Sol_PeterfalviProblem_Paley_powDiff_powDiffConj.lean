-- Prove2me | solution 1 for PeterfalviProblem.Paley.powDiff_powDiffConj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:44:48.0538+00:00
-- url     : https://prove2.me/submissions/34a15262-def7-4caf-b42d-420020a4ae79

import Mathlib.FieldTheory.Finite.Basic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
import Theorems.hex_7b.hex_91.Thm_PeterfalviProblem_Paley_pow_pow_mul_self
import Theorems.hex_b6.hex_fb.Thm_PeterfalviProblem_Paley_powDiffConj_add_one
section
namespace PeterfalviProblem.Paley
open Finset
variable {F : Type*} [Field F]
section PowDiff
variable {E : ℕ}
section Conjugation
private theorem pow_mul_pow_mul_self (hcube : ∀ z : F, z ^ (E * E * E) = z) (x w : F) :
    (x ^ E * w) ^ (E * E) = x * w ^ (E * E) := by
  rw [mul_pow, pow_pow_mul_self hcube]
end Conjugation
end PowDiff
end PeterfalviProblem.Paley
end

set_option autoImplicit false
open PeterfalviProblem PeterfalviProblem.Paley
open Finset
variable {F : Type*} [Field F]
variable {E : ℕ}
namespace PeterfalviProblem.Paley
theorem _root_.solution (hcube : ∀ z : F, z ^ (E * E * E) = z) (a : F) :
    powDiff (E * E) (powDiffConj E a) = (powDiff E a)⁻¹ ^ (E * E) := by
  rw [powDiff, powDiffConj_add_one hcube, powDiffConj, pow_mul_pow_mul_self hcube,
    pow_mul_pow_mul_self hcube]
  ring
end PeterfalviProblem.Paley
