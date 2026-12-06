-- Prove2me | solution 1 for GlobalTheory.QDom.countable_numberField
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T23:01:22.488482+00:00
-- url     : https://prove2.me/submissions/2f82a474-6323-477f-8f6e-a85dfc39b711

import Mathlib
set_option autoImplicit false

theorem solution {E : Type} [Field E] [NumberField E] : Countable E := by
  let b := Module.finBasis ℚ E
  exact b.equivFun.toEquiv.countable_iff.mpr inferInstance
