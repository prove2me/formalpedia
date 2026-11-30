-- Prove2me | solution 2 for ClassNumberFormula.exists_kronecker_eq_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T10:50:50.33983+00:00
-- url     : https://prove2.me/submissions/16d8d6a2-6ad0-4fe9-bfb3-7e60f2eae348

import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_51.hex_34.Thm_ClassNumberFormula_discr_is_fundamental_of_finrank_two
import Theorems.hex_29.hex_17.Thm_ClassNumberFormula_exists_kroneckerSymbol_eq_neg_one_of_fundamental

set_option autoImplicit false
set_option linter.unusedVariables false

open NumberField

/-- Corrected reduction: use that `discr K` is fundamental, then the
strengthened Kronecker nonvanishing lemma. -/
theorem solution (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) [NeZero (discr K).natAbs]
    (χ : DirichletCharacter ℂ (discr K).natAbs)
    (hχ : ∀ n : ℕ, χ n = (ClassNumberFormula.kroneckerSymbol (discr K) n : ℂ)) :
    ∃ n : ℕ, χ n = -1 := by
  have hd : 2 < |discr K| :=
    NumberField.abs_discr_gt_two (by omega)
  have hfund : ClassNumberFormula.IsFundamentalDiscriminant (discr K) :=
    ClassNumberFormula.discr_is_fundamental_of_finrank_two K hK
  exact ClassNumberFormula.exists_kroneckerSymbol_eq_neg_one_of_fundamental
    (discr K) hd hfund χ hχ
