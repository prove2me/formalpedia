-- Prove2me | solution 1 for ClassNumberFormula.exists_kronecker_eq_neg_one
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T10:11:38.286686+00:00
-- url     : https://prove2.me/submissions/b567980b-311a-439d-8cdf-4aabffeeed0a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_4b.hex_f0.Thm_ClassNumberFormula_exists_nat_kroneckerSymbol_eq_neg_one

set_option autoImplicit false
set_option linter.unusedVariables false

open NumberField

theorem solution (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (ClassNumberFormula.kroneckerSymbol (discr K) n : ℂ)) :
    ∃ n : ℕ, χ n = -1 := by
  have hd : 2 < |discr K| :=
    NumberField.abs_discr_gt_two (by omega)
  exact ClassNumberFormula.exists_nat_kroneckerSymbol_eq_neg_one (discr K) hd χ hχ
