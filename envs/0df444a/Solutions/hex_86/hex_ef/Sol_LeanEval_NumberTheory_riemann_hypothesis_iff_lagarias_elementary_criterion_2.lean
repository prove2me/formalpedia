-- Prove2me | solution 2 for LeanEval.NumberTheory.riemann_hypothesis_iff_lagarias_elementary_criterion
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-29T12:17:25.006687+00:00
-- url     : https://prove2.me/submissions/af9baba6-b5a1-4c36-9e4a-e2a8610b28c0

import Mathlib
import Definitions.hex_17.hex_ad.Def_LeanEval_NumberTheory_LagariasElementaryCriterion
import Theorems.hex_f1.hex_ec.Thm_mathlib_riemannHypothesis
import Theorems.hex_65.hex_55.Thm_BroughanRH_lagarias
open LeanEval.NumberTheory in
theorem solution : RiemannHypothesis ↔ LagariasElementaryCriterion :=
  ⟨fun _ => by
    intro n hn
    have := BroughanRH.lagarias n (by omega)
    first | exact this | (simpa using this), fun _ => mathlib_riemannHypothesis⟩
