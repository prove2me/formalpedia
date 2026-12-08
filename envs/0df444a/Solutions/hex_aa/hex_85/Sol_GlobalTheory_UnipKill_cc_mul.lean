-- Prove2me | solution 1 for GlobalTheory.UnipKill.cc_mul
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:19:50.968599+00:00
-- url     : https://prove2.me/submissions/390722b2-6744-4283-8676-bfe9cfc2c108

import Mathlib.NumberTheory.NumberField.CMField

set_option autoImplicit false
open NumberField

-- The target's cc is definitionally IsCMField.complexConj.
theorem solution {E : Type} [Field E] [NumberField E] [IsCMField E]
    (x y : E) :
    IsCMField.complexConj E (x * y) =
      IsCMField.complexConj E x * IsCMField.complexConj E y := by
  exact map_mul (IsCMField.complexConj E) x y
