-- Prove2me | solution 2 for LastDigitPaper.Series.support_copLambda_term
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T17:54:07.157159+00:00
-- url     : https://prove2.me/submissions/494269c0-a038-43b0-b6c6-07e7a7fc500c

import Mathlib
import Definitions.hex_4c.hex_8d.Def_Paper_Series_Defs

set_option autoImplicit false

open Complex DirichletCharacter ArithmeticFunction

theorem solution (s : ℂ) :
    Function.support (LSeries.term LastDigitPaper.Series.copLambda s) ⊆ {n | IsPrimePow n} := by
  intro n hn
  by_contra h
  apply hn
  have h0 : (Λ n) = 0 := by
    by_contra h'
    exact h (vonMangoldt_ne_zero_iff.mp h')
  by_cases hn0 : n = 0
  · simp [LSeries.term, hn0]
  · rw [LSeries.term_of_ne_zero hn0]
    simp [LastDigitPaper.Series.copLambda, h0]
