-- Prove2me | solution 1 for PeterfalviProblem.Paley.powDiff_powDiffConjNeg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:44:50.680529+00:00
-- url     : https://prove2.me/submissions/28c8d2a9-405c-4c1f-8697-7f059b97e4e0

import Mathlib.FieldTheory.Finite.Basic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
import Theorems.hex_7b.hex_91.Thm_PeterfalviProblem_Paley_pow_pow_mul_self
import Theorems.hex_98.hex_37.Thm_PeterfalviProblem_Paley_powDiffConjNeg_add_one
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
theorem _root_.solution (hE : Odd E) (hcube : ∀ z : F, z ^ (E * E * E) = z) (a : F) :
    powDiff (E * E) (powDiffConjNeg E a) = (powDiff E a)⁻¹ ^ (E * E) := by
  have hodd : Odd (E * E) := hE.mul hE
  have hneg : ∀ x : F, (-x ^ E * (powDiff E a)⁻¹) ^ (E * E)
      = -(x * (powDiff E a)⁻¹ ^ (E * E)) := by
    intro x
    rw [neg_mul, hodd.neg_pow, pow_mul_pow_mul_self hcube]
  rw [powDiff, powDiffConjNeg_add_one hcube, powDiffConjNeg, hneg a, hneg (a + 1)]
  ring
end PeterfalviProblem.Paley
