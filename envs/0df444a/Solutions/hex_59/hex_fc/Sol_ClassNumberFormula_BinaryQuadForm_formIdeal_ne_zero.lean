-- Prove2me | solution 1 for ClassNumberFormula.BinaryQuadForm.formIdeal_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-30T18:37:12.50955+00:00
-- url     : https://prove2.me/submissions/df03f485-3061-4fc8-9c5f-62dda136fac7

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
open NumberField NumberField.InfinitePlace
open ClassNumberFormula

theorem solution (m : ℤ) [Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))]
    (f : BinaryQuadForm) (hf : f.disc = quadDisc m) (ha : f.a ≠ 0) :
    f.formIdeal m hf ≠ 0 := by
  intro h
  have hmem : (f.a : 𝓞 (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)))) ∈ f.formIdeal m hf :=
    Ideal.subset_span (by simp)
  rw [h, Submodule.zero_eq_bot, Ideal.mem_bot] at hmem
  exact ha (by exact_mod_cast hmem)
