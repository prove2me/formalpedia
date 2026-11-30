-- Prove2me | solution 1 for ClassNumberFormula.ideal_count_mul_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T11:29:35.419577+00:00
-- url     : https://prove2.me/submissions/57c719a1-8acb-4658-a18c-19f67a9e2f81

import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_f4.hex_d8.Thm_ClassNumberFormula_ideals_norm_mul_equiv_prod

set_option autoImplicit false
set_option linter.unusedVariables false

open NumberField

theorem solution (K : Type*) [Field K] [NumberField K]
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hmn : Nat.Coprime m n) :
    (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} : ℂ) =
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} : ℂ) *
      (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ) := by
  obtain ⟨e⟩ := ClassNumberFormula.ideals_norm_mul_equiv_prod K hm hn hmn
  have hcard :
      Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m * n} =
        Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = m} *
          Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} := by
    rw [Nat.card_congr e, Nat.card_prod]
  exact_mod_cast hcard
