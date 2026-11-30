-- Prove2me | solution 1 for ClassNumberFormula.kronecker_character_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T08:07:46.483051+00:00
-- url     : https://prove2.me/submissions/8f85fa5e-b0f9-448d-9eeb-cebaa8b3c543

import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_7c.hex_76.Thm_ClassNumberFormula_exists_kronecker_eq_neg_one

set_option autoImplicit false
set_option linter.unusedVariables false

open NumberField

theorem solution (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (ClassNumberFormula.kroneckerSymbol (discr K) n : ℂ)) :
    χ ≠ 1 := by
  obtain ⟨n, hn⟩ := ClassNumberFormula.exists_kronecker_eq_neg_one K hK χ hχ
  intro hχ1
  have hunit : IsUnit (n : ZMod (discr K).natAbs) := by
    have hne0 : χ n ≠ 0 := by
      rw [hn]
      exact (by norm_num : (-1 : ℂ) ≠ 0)
    exact (MulChar.apply_ne_zero_iff (χ := χ)).1 hne0
  have hval : χ n = 1 := by
    rw [hχ1]
    exact MulChar.one_apply hunit
  have hbad : (1 : ℂ) = (-1 : ℂ) := hval.symm.trans hn
  exact (by norm_num : (1 : ℂ) ≠ -1) hbad
