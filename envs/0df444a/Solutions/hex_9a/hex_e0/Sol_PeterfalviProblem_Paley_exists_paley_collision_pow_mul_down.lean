-- Prove2me | solution 1 for PeterfalviProblem.Paley.exists_paley_collision_pow_mul_down
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:46:45.881858+00:00
-- url     : https://prove2.me/submissions/1edc8de9-4393-4c01-8dd4-583dba881719

import Mathlib.FieldTheory.Finite.Basic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
import Theorems.hex_b9.hex_8f.Thm_PeterfalviProblem_Paley_exists_paley_collision_pow_mul
import Theorems.hex_72.hex_f9.Thm_PeterfalviProblem_Paley_powDiff_pow_mul_pow_mul

set_option autoImplicit false
open PeterfalviProblem PeterfalviProblem.Paley
open Finset
variable {F : Type*} [Field F]
variable {E : ℕ}
namespace PeterfalviProblem.Paley
theorem _root_.solution [Fintype F] (h2 : ringChar F ≠ 2)
    (h4 : Fintype.card F % 4 = 3)
    (hE : Odd E) (hcube : ∀ z : F, z ^ (E * E * E) = z) {a b : F} (ha : a ∈ paleySet F)
    (hb : b ∈ paleySet F) (hab : a ≠ b) (hval : powDiff (E * E) a = powDiff (E * E) b) :
    ∃ c ∈ paleySet F, ∃ d ∈ paleySet F, c ≠ d ∧ powDiff E c = powDiff E d := by
  have hcube' : ∀ z : F, z ^ ((E * E) * (E * E) * (E * E)) = z := by
    intro z
    calc z ^ ((E * E) * (E * E) * (E * E)) = z ^ ((E * E * E) * (E * E * E)) := by ring_nf
      _ = (z ^ (E * E * E)) ^ (E * E * E) := by rw [pow_mul]
      _ = z := by rw [hcube, hcube]
  obtain ⟨c, hc, d, hd, hcd, hcdval⟩ :=
    exists_paley_collision_pow_mul h2 h4 (hE.mul hE) hcube' ha hb hab hval
  exact ⟨c, hc, d, hd, hcd, by
    rwa [powDiff_pow_mul_pow_mul hcube, powDiff_pow_mul_pow_mul hcube] at hcdval⟩
end PeterfalviProblem.Paley
