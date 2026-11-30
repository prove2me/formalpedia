-- Prove2me | solution 1 for PeterfalviProblem.Paley.powDiff_pow_mul_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:45:13.758081+00:00
-- url     : https://prove2.me/submissions/6d76b035-f450-40d9-a95f-d20ec5b7aab4

import Mathlib.FieldTheory.Finite.Basic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet

set_option autoImplicit false
open PeterfalviProblem PeterfalviProblem.Paley
open Finset
variable {F : Type*} [Field F]
variable {E : ℕ}
namespace PeterfalviProblem.Paley
theorem _root_.solution (hcube : ∀ z : F, z ^ (E * E * E) = z) (a : F) :
    powDiff ((E * E) * (E * E)) a = powDiff E a := by
  have hpt : ∀ z : F, z ^ ((E * E) * (E * E)) = z ^ E := by
    intro z
    calc z ^ ((E * E) * (E * E)) = z ^ ((E * E * E) * E) := by ring_nf
      _ = (z ^ (E * E * E)) ^ E := by rw [pow_mul]
      _ = z ^ E := by rw [hcube]
  simp only [powDiff, hpt]
end PeterfalviProblem.Paley
