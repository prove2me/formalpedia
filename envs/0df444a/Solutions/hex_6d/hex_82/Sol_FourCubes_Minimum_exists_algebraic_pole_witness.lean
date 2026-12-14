-- Prove2me | solution 1 for FourCubes.Minimum.exists_algebraic_pole_witness
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:30:27.880227+00:00
-- url     : https://prove2.me/submissions/ab32e90e-7570-445f-8d77-e085f54a1a6c

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization

set_option autoImplicit false


section

/-! The integral-preimage obstruction in Section 4, once the residue
witnesses at the poles have been constructed. -/
namespace FourCubes.Minimum









/-- A prime factor of a denominator has an algebraic zero where the
reduced numerator and some test coordinate are both nonzero. -/
theorem _root_.solution {σ ι K : Type*} [Finite σ] [Field K]
    [Algebra ℚ K] [IsAlgClosed K]
    (H : ι → MvPolynomial σ ℚ) (p numerator denominator : MvPolynomial σ ℚ)
    (hp : Prime p) (hd : p ∣ denominator) (hn : ¬ p ∣ numerator)
    (hH : ∃ j, ¬ p ∣ H j) :
    ∃ x : σ → K, MvPolynomial.aeval x denominator = 0 ∧
      MvPolynomial.aeval x numerator ≠ 0 ∧ ∃ j, MvPolynomial.aeval x (H j) ≠ 0 := by
  obtain ⟨j,hj⟩ := hH
  let I := Ideal.span ({p} : Set (MvPolynomial σ ℚ))
  letI : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hnmem : numerator * H j ∉ I := by
    intro h
    exact (hp.dvd_mul.mp (Ideal.mem_span_singleton.mp h)).elim hn hj
  have hx : ∃ x ∈ MvPolynomial.zeroLocus K I, MvPolynomial.aeval x (numerator * H j) ≠ 0 := by
    by_contra! h
    have hm := MvPolynomial.mem_vanishingIdeal_iff.mpr h
    rw [MvPolynomial.IsPrime.vanishingIdeal_zeroLocus] at hm
    exact hnmem hm
  obtain ⟨x,hx,hne⟩ := hx
  rw [map_mul] at hne
  exact ⟨x, hx _ (Ideal.mem_span_singleton.mpr hd),
    fun h => hne (by rw [h, zero_mul]), j, fun h => hne (by rw [h, mul_zero])⟩





end FourCubes.Minimum

end
