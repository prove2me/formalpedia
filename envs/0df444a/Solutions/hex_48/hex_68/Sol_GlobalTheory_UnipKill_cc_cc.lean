-- Prove2me | solution 1 for GlobalTheory.UnipKill.cc_cc
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:45:25.207146+00:00
-- url     : https://prove2.me/submissions/d740b949-df28-49f8-bd3e-49a37eb9b144

import Mathlib.NumberTheory.NumberField.CMField

set_option autoImplicit false
open NumberField

theorem solution {E : Type} [Field E] [NumberField E] [IsCMField E]
    (x : E) : IsCMField.complexConj E (IsCMField.complexConj E x) = x := by
  exact IsCMField.complexConj_apply_apply E x

#print axioms solution
