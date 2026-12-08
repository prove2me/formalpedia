-- Prove2me | solution 1 for Formalism.L2.Col.localizationAt_mono
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T18:02:18.084792+00:00
-- url     : https://prove2.me/submissions/00004a58-d9aa-4844-bbfa-26721ee798a2

import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

set_option autoImplicit false

open NumberField IsDedekindDomain

theorem solution {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
    (P : HeightOneSpectrum (𝓞 E))
    {A B : Submodule (𝓞 E) (Fin n → E)} (h : A ≤ B) :
    ∀ ⦃x : Fin n → E⦄,
      (∃ s ∈ P.asIdeal.primeCompl, s • x ∈ A) →
      (∃ s ∈ P.asIdeal.primeCompl, s • x ∈ B) := by
  rintro x ⟨s, hs, hx⟩
  exact ⟨s, hs, h hx⟩
