-- Prove2me | solution 1 for GlobalTheory.algInt_dvd_nonzero_intCast
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T04:39:43.914094+00:00
-- url     : https://prove2.me/submissions/2bc53319-5444-4840-babe-aaae3504f1f5

import Mathlib

open NumberField

theorem solution : ∀ (E : Type) [Field E] [NumberField E] (u : 𝓞 E), u ≠ 0 →
    ∃ c : ℤ, c ≠ 0 ∧ u ∣ (c : 𝓞 E) := by
  intro E _ _ u hu
  refine ⟨(Ideal.absNorm (Ideal.span {u}) : ℤ), ?_, ?_⟩
  · have : Ideal.absNorm (Ideal.span {u}) ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact hu
    exact_mod_cast this
  · have := Ideal.absNorm_mem (Ideal.span {u})
    rw [Ideal.mem_span_singleton] at this
    exact_mod_cast this
