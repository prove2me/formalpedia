-- Prove2me | solution 1 for GlobalTheory.HeightOnePrimeMembership.exists_heightOne_mem
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T01:05:20.15659+00:00
-- url     : https://prove2.me/submissions/3e915f47-aa0a-4015-80ea-6f91e74f986d

import Mathlib

open NumberField

theorem solution (E : Type) [Field E] [NumberField E] {p : ℕ} (hp : Nat.Prime p) :
    ∃ w : IsDedekindDomain.HeightOneSpectrum (RingOfIntegers E), (p : RingOfIntegers E) ∈ w.asIdeal := by
  have hnonunit : ¬ IsUnit (p : RingOfIntegers E) := by
    intro hu
    have hnorm : IsUnit (Algebra.norm ℤ (p : RingOfIntegers E)) := hu.map _
    have hcast : (p : RingOfIntegers E) = algebraMap ℤ (RingOfIntegers E) (p : ℤ) := by
      simp
    rw [hcast, Algebra.norm_algebraMap] at hnorm
    have hdegree : Module.finrank ℤ (RingOfIntegers E) ≠ 0 := Module.finrank_pos.ne'
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit ((isUnit_pow_iff hdegree).mp hnorm)
  have hproper : Ideal.span {(p : RingOfIntegers E)} ≠ ⊤ := fun ht =>
    hnonunit (Ideal.span_singleton_eq_top.mp ht)
  obtain ⟨M, hM, hspan⟩ := Ideal.exists_le_maximal _ hproper
  have hmem : (p : RingOfIntegers E) ∈ M := hspan (Ideal.mem_span_singleton_self _)
  have hne : (p : RingOfIntegers E) ≠ 0 := by
    exact_mod_cast hp.ne_zero
  refine ⟨⟨M, hM.isPrime, ?_⟩, hmem⟩
  intro hbot
  exact hne (by simpa [hbot] using hmem)
