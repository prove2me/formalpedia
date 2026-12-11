-- Prove2me | solution 1 for GlobalTheory.LevelSeries.isIntegral_of_finAdele_valuation_le_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T23:27:56.86048+00:00
-- url     : https://prove2.me/submissions/0ea9c2e4-0785-44cd-9d31-0e1c73b090e7

import Mathlib

set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open scoped TensorProduct Classical

theorem solution {E : Type} [Field E] [NumberField E] (x : E)
    (h : ∀ Q : HeightOneSpectrum (𝓞 E), Valued.v ((algebraMap E (FiniteAdeleRing (𝓞 E) E) x) Q) ≤ 1) :
    IsIntegral ℤ x := by
  have h1 : ∀ Q : HeightOneSpectrum (𝓞 E), Q.valuation E x ≤ 1 := by
    intro Q
    have := h Q
    rwa [show (algebraMap E (FiniteAdeleRing (𝓞 E) E) x) Q = (x : Q.adicCompletion E) from rfl,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation'] at this
  obtain ⟨y, hy⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one E x h1
  rw [← hy]
  exact y.isIntegral_coe
