-- Prove2me | solution 1 for ClassNumberFormula.quadratic_ideal_count_at_prime_pow_of_chi_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T11:27:02.189243+00:00
-- url     : https://prove2.me/submissions/beba8e64-ae22-4e5b-9fa6-652c7700ccb8

import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_68.hex_cd.Thm_ClassNumberFormula_chi_eq_zero_implies_prime_dvd_discr
import Theorems.hex_dc.hex_2f.Thm_ClassNumberFormula_quadratic_ideal_count_at_prime_pow_of_dvd_discr

set_option autoImplicit false
set_option linter.unusedVariables false

open NumberField

theorem solution (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (ClassNumberFormula.kroneckerSymbol (discr K) n : ℂ))
    (p : ℕ) (hp : p.Prime) (k : ℕ) (hχp : χ p = 0) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ k} : ℂ) = 1 := by
  have hdvd : (p : ℤ) ∣ discr K :=
    ClassNumberFormula.chi_eq_zero_implies_prime_dvd_discr K χ hχ p hp hχp
  exact ClassNumberFormula.quadratic_ideal_count_at_prime_pow_of_dvd_discr K hK p hp k hdvd
