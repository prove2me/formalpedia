-- Prove2me | solution 1 for IntersubjGPT.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:57:29.658839+00:00
-- url     : https://prove2.me/submissions/1c31dc1c-875e-445a-a853-9f2376bbb00b

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Theorems.hex_15.hex_0b.Thm_IntersubjGPT_lemma_5

open IntersubjGPT
/-- Proposition 1 (p. 3). A measurement is intersubjective if and only if it is sharp. -/
theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type*} [Fintype X] (A : X → Sys.S → ℝ) (hA : A ∈ Meas (effects Sys.S) 1 X) :
    IsIntersubjective (effects Sys.S) 1 A ↔ IsSharp (effects Sys.S) 1 A := by
  have h := lemma_5 Sys A hA 1
  constructor
  · intro hI
    have := h.2 hI
    norm_num at this
    exact this
  · intro hS
    have := h.1 hS
    norm_num at this
    exact this
