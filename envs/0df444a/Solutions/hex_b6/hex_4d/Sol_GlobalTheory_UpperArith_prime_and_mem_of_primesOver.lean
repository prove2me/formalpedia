-- Prove2me | solution 1 for GlobalTheory.UpperArith.prime_and_mem_of_primesOver
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:43:45.81398+00:00
-- url     : https://prove2.me/submissions/1c792b1d-84e0-4d7c-b892-c3ce11a0e4c6

import Mathlib
set_option maxHeartbeats 400000

open NumberField Module
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {U C : Type} [Group U] [MulAction U C]

theorem solution {g : ℕ} {P : Ideal (𝓞 E)}
    (hP : P ∈ (Ideal.span {(g : ℤ)}).primesOver (𝓞 E)) : P.IsPrime ∧ (g : 𝓞 E) ∈ P := by
  obtain ⟨hprime, hlies⟩ := hP
  refine ⟨hprime, ?_⟩
  have h1 : (g : ℤ) ∈ Ideal.span {(g : ℤ)} := Ideal.mem_span_singleton_self _
  rw [hlies.over] at h1
  simpa [Ideal.under] using h1

