-- Prove2me | solution 1 for ClassNumberFormula.not_factorsThrough_proper_of_fundamental_kronecker
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T14:16:56.834082+00:00
-- url     : https://prove2.me/submissions/b4cb9b0c-1e87-40f2-964d-43c130ad5a5e

import Mathlib.NumberTheory.DirichletCharacter.Basic
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_f5.hex_29.Thm_ClassNumberFormula_not_factorsThrough_proper_of_fund_one_mod_four
import Theorems.hex_56.hex_95.Thm_ClassNumberFormula_not_factorsThrough_proper_of_fund_four_mul

set_option autoImplicit false
set_option linter.unusedVariables false

open ClassNumberFormula DirichletCharacter

theorem solution (d : ℤ)
    (hd : 2 < |d|) (hfund : IsFundamentalDiscriminant d)
    (χ : DirichletCharacter ℂ d.natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ))
    (m : ℕ) (hm : m ∣ d.natAbs) (hm_lt : m < d.natAbs) :
    ¬ FactorsThrough χ m := by
  -- IsFundamentalDiscriminant = d≠1 ∧ (one_mod_four ∨ four_mul)
  rcases hfund with ⟨h1, hcases⟩
  rcases hcases with hodd | heven
  · rcases hodd with ⟨hmod, hsq⟩
    exact not_factorsThrough_proper_of_fund_one_mod_four d hd h1 hmod hsq χ hχ m hm hm_lt
  · rcases heven with ⟨m0, heq, hm0, hsq⟩
    exact not_factorsThrough_proper_of_fund_four_mul d hd h1 m0 heq hm0 hsq χ hχ m hm hm_lt
