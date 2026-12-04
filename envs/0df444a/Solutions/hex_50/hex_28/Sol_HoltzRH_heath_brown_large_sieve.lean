-- Prove2me | solution 1 for HoltzRH.heath_brown_large_sieve
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-04T21:03:32.949118+00:00
-- url     : https://prove2.me/submissions/fd1ed937-4c0a-47c2-a869-e0ba33db235d

import Mathlib
import Theorems.hex_44.hex_cf.Thm_OAI_Ostmann_publishedQuadraticLargeSieve

/-!
Heath-Brown's quadratic large sieve (Acta Arith. 72 (1995), Theorem 1), as cited by
Holtz, "The Riemann Hypothesis for humans" (arXiv:2612.03144). The statement is the
same as `OAI.Ostmann.PublishedQuadraticLargeSieve`, proved on the platform from
OpenAI's openai/math development; this file only unfolds the definitions.
-/

open Finset

theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ M N : ℕ, 1 ≤ M → 1 ≤ N → ∀ a : ℕ → ℂ,
      ∑ m ∈ (Icc 1 M).filter (fun m => Odd m ∧ Squarefree m),
          ‖∑ n ∈ (Icc 1 N).filter (fun n => Odd n ∧ Squarefree n),
              a n * ((jacobiSym n m : ℤ) : ℂ)‖ ^ 2
        ≤ C * ((M : ℝ) * N) ^ ε * ((M : ℝ) + N) *
            ∑ n ∈ (Icc 1 N).filter (fun n => Odd n ∧ Squarefree n), ‖a n‖ ^ 2 := by
  obtain ⟨C, -, hC⟩ := OAI.Ostmann.publishedQuadraticLargeSieve ε hε
  exact ⟨C, fun M N hM hN a => hC M N hM hN a⟩

