-- Prove2me | solution 1 for ClassNumberFormula.formClassNumber_eq_classNumber_neg
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-12-03T19:26:27.407649+00:00
-- url     : https://prove2.me/submissions/110c4143-f5da-4918-aa11-2f5d51f15f5b

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
import Definitions.hex_7a.hex_59.Def_ClassNumberFormula_FormClassNumber
import Definitions.hex_8e.hex_1c.Def_ClassNumberFormula_FormIdeal
import Theorems.hex_a5.hex_1c.Thm_ClassNumberFormula_fundamental_kernel
import Theorems.hex_c4.hex_24.Thm_ClassNumberFormula_irreducible_X_sq_sub_C_of_squarefree
import Theorems.hex_21.hex_4a.Thm_ClassNumberFormula_exists_algEquiv_adjoinRoot_of_discr_eq
import Theorems.hex_ea.hex_53.Thm_ClassNumberFormula_classNumber_eq_of_algEquiv
import Theorems.hex_5d.hex_5d.Thm_ClassNumberFormula_formClassNumber_eq_classNumber_model_neg
open NumberField NumberField.InfinitePlace

open ClassNumberFormula in
theorem solution (d : ℤ) (hd : IsFundamentalDiscriminant d)
    (hneg : d < 0) (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) (hdK : discr K = d) :
    formClassNumber d = NumberField.classNumber K := by
  obtain ⟨m, hm, hm0, hm1, hmd, -⟩ := fundamental_kernel d hd
  have : Fact (Irreducible (Polynomial.X ^ 2 - Polynomial.C (m : ℚ))) :=
    ⟨irreducible_X_sq_sub_C_of_squarefree m hm hm0 hm1⟩
  obtain ⟨e⟩ := exists_algEquiv_adjoinRoot_of_discr_eq K hK m hm hm0 hm1 (hdK.trans hmd.symm)
  rw [classNumber_eq_of_algEquiv K _ e, ← hmd]
  exact formClassNumber_eq_classNumber_model_neg m hm hm0 hm1 (hmd ▸ hneg)
