-- Prove2me | solution 1 for ClassNumberFormula.discr_is_fundamental_of_finrank_two
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T11:27:47.637877+00:00
-- url     : https://prove2.me/submissions/b53f74d0-a6ed-4789-be92-373d39feb10c

import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Theorems.hex_e7.hex_c5.Thm_ClassNumberFormula_discr_ne_one_of_finrank_two
import Theorems.hex_ec.hex_e5.Thm_ClassNumberFormula_discr_squarefree_of_one_mod_four_of_finrank_two
import Theorems.hex_44.hex_98.Thm_ClassNumberFormula_discr_eq_four_mul_of_not_one_mod_four_of_finrank_two

set_option autoImplicit false

open NumberField

/-- Classical fundamental-discriminant characterisation for quadratic fields:
`discr ≠ 1` plus the squarefree / `4m` dichotomy. -/
theorem solution (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) :
    ClassNumberFormula.IsFundamentalDiscriminant (discr K) := by
  refine ⟨ClassNumberFormula.discr_ne_one_of_finrank_two K hK, ?_⟩
  by_cases hmod : discr K % 4 = 1
  · exact Or.inl ⟨hmod,
      ClassNumberFormula.discr_squarefree_of_one_mod_four_of_finrank_two K hK hmod⟩
  · exact Or.inr
      (ClassNumberFormula.discr_eq_four_mul_of_not_one_mod_four_of_finrank_two K hK hmod)
