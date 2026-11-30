-- Prove2me | solution 1 for ClassNumberFormula.conductor_kronecker_eq_natAbs_of_fundamental
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T14:07:02.399525+00:00
-- url     : https://prove2.me/submissions/47f57466-b518-40ab-b483-1e1ed54e83f2

import Mathlib.NumberTheory.DirichletCharacter.Basic
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_7c.hex_69.Thm_ClassNumberFormula_not_factorsThrough_proper_of_fundamental_kronecker

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

open ClassNumberFormula DirichletCharacter

/-- Conductor equals level once no proper divisor factors the character. -/
theorem solution (d : ℤ)
    (hd : 2 < |d|) (hfund : IsFundamentalDiscriminant d)
    (χ : DirichletCharacter ℂ d.natAbs)
    (hχ : ∀ n : ℕ, χ n = (kroneckerSymbol d n : ℂ)) :
    conductor χ = d.natAbs := by
  have hne : d.natAbs ≠ 0 := by
    intro h0
    have : d = 0 := Int.natAbs_eq_zero.mp h0
    simp [this] at hd
  haveI : NeZero d.natAbs := ⟨hne⟩
  -- conductor ∣ level always
  have hdiv : conductor χ ∣ d.natAbs := conductor_dvd_level (χ := χ)
  -- conductor factors through
  have hft : FactorsThrough χ (conductor χ) := factorsThrough_conductor χ
  -- If conductor < level, contradict the proper-divisor child
  by_cases hlt : conductor χ < d.natAbs
  · exact (not_factorsThrough_proper_of_fundamental_kronecker d hd hfund χ hχ
        (conductor χ) hdiv hlt hft).elim
  · -- conductor ≤ level from dvd; not < ⇒ =
    have hle : conductor χ ≤ d.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdiv
    omega
