-- Prove2me | solution 1 for GlobalTheory.UnipKill.cc_natCast
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:47:37.462837+00:00
-- url     : https://prove2.me/submissions/c81671b9-c461-488d-b570-368158dac892

import Mathlib.NumberTheory.NumberField.CMField

set_option autoImplicit false

open NumberField

theorem solution {E : Type} [Field E] [NumberField E] [IsCMField E]
    (n : ℕ) : IsCMField.complexConj E (n : E) = n := by
  exact map_natCast (IsCMField.complexConj E) n
