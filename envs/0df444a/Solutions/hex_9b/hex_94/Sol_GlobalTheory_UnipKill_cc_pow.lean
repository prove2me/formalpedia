-- Prove2me | solution 1 for GlobalTheory.UnipKill.cc_pow
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:20:02.061386+00:00
-- url     : https://prove2.me/submissions/04a87afb-f820-4046-874c-2dbcb1dec094

import Mathlib.NumberTheory.NumberField.CMField

set_option autoImplicit false
open NumberField

-- The target's cc is definitionally IsCMField.complexConj.
theorem solution {E : Type} [Field E] [NumberField E] [IsCMField E]
    (x : E) (n : ℕ) :
    IsCMField.complexConj E (x ^ n) = (IsCMField.complexConj E x) ^ n := by
  exact map_pow (IsCMField.complexConj E) x n
