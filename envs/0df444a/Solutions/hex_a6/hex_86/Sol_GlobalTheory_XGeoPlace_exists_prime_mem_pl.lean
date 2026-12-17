-- Prove2me | solution 1 for GlobalTheory.XGeoPlace.exists_prime_mem_pl
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:47:49.366605+00:00
-- url     : https://prove2.me/submissions/8a624f91-cb95-456d-9a86-cff3b5301cb7

import Mathlib
set_option maxHeartbeats 400000

open MeasureTheory IsDedekindDomain NumberField Matrix
open ValuativeRel IsLocalRing
open scoped TensorProduct Classical
noncomputable section

theorem solution {E : Type} [Field E] [NumberField E] (PP : HeightOneSpectrum (𝓞 E)) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ (ℓ : 𝓞 E) ∈ PP.asIdeal := by
  have hP : PP.asIdeal.IsPrime := PP.isPrime
  have hne : PP.asIdeal.under ℤ ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int (Ideal.under ℤ PP.asIdeal)
  have hpr : (PP.asIdeal.under ℤ).IsPrime := inferInstance
  set q := Submodule.IsPrincipal.generator (PP.asIdeal.under ℤ) with hq
  have hqprime : Prime q := by
    have hq0 : q ≠ 0 := by
      intro h; apply hne
      rw [← Ideal.span_singleton_generator (PP.asIdeal.under ℤ), ← hq, h]; simp
    rw [← Ideal.span_singleton_prime hq0, hq, Ideal.span_singleton_generator]; exact hpr
  have hqmem : q ∈ PP.asIdeal.under ℤ := Submodule.IsPrincipal.generator_mem _
  refine ⟨q.natAbs, Int.prime_iff_natAbs_prime.1 hqprime, ?_⟩
  have h1 : ((q : ℤ) : 𝓞 E) ∈ PP.asIdeal := by simpa [Ideal.under] using hqmem
  rcases Int.natAbs_eq q with h | h
  · rw [h] at h1; simpa using h1
  · rw [h] at h1; simpa using h1

