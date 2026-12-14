-- Prove2me | solution 1 for POLY.exists_le_associated_of_mul_associated_prod
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:59:41.632636+00:00
-- url     : https://prove2.me/submissions/e66ced70-2df2-4797-b5bb-2fd46cb5bbee

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination
import Definitions.hex_a7.hex_56.Def_FourCubesMinimum_POLY_Irreducibility_HilbertProgression
import Definitions.hex_82.hex_a6.Def_FourCubesMinimum_POLY_Irreducibility_HilbertKronecker

set_option autoImplicit false


section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
-/



/-!
# Kronecker's reduction for Hilbert's irreducibility theorem

The Kronecker substitution `x_k ↦ X ^ e_k` reduces irreducibility questions for polynomials in
several variables `x₁, …, x_s` to one variable. If `F` is irreducible over a factorial domain
`R` and its specialization `F_t` under a ring homomorphism `R →+* K` to a field factors as
`a * b`, then the Kronecker substitution of `a` is, up to a constant, the specialization of a
subproduct `P` of the irreducible factors of the Kronecker substitution `G` of `F`, provided those
factors stay irreducible. Inverting the substitution, `F_t` is then a multiple of the
specialization of `kroneckerInv P * kroneckerInv Q`, with `Q` the complementary subproduct; this
excludes `t` outside the zero set of a nonzero coefficient minor unless `F` itself is
proportional to `kroneckerInv P * kroneckerInv Q`, which by irreducibility forces one factor to be
constant. Hence Hilbert's irreducibility theorem in one variable `x`, together with the
nonvanishing of nonzero parameter polynomials, implies the theorem in several variables.

## Main definitions

* `POLY.MvPolynomial.kronecker e`: the Kronecker substitution `x_k ↦ X ^ e_k`.
* `POLY.MvPolynomial.kroneckerInv T e`: its left inverse on polynomials supported in `T`.
* `POLY.MvPolynomial.kroneckerFactors e F`: the irreducible factors of positive degree of the
  Kronecker substitution of `F`.

## Main results

* `POLY.exists_le_associated_of_mul_associated_prod`: splitting a product of primes between two
  factors.
* `POLY.MvPolynomial.irreducible_map_of_kronecker`: the pointwise reduction.
* `POLY.MvPolynomial.holdsOnSubprogressions_irreducible_map`: the reduction for properties
  holding on subprogressions.

## Implementation notes

The separating weight `e` is provided by TauCeti (`Finsupp.exists_injOn_weight`), and the
inversion of the substitution on separated supports by TauCeti's
`MvPolynomial.coeff_aeval_X_pow_weight`.

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Section 4.4, proof of Theorem 46 (the reduction to one variable by Kronecker's
  substitution).
-/


namespace POLY

/-- If `p * q` is associated to a product of primes `f i`, `i ∈ L`, then `p` and `q` are
associated to the products over complementary parts `I ≤ L` and `L - I`. -/
theorem _root_.solution {M₀ ι : Type*} [DecidableEq ι]
    [CommMonoidWithZero M₀] [IsCancelMulZero M₀] (f : ι → M₀) (L : Multiset ι)
    (hL : ∀ i ∈ L, Prime (f i))
    {p q : M₀} (h : Associated (p * q) (L.map f).prod) :
    ∃ I ≤ L, Associated p (I.map f).prod ∧ Associated q ((L - I).map f).prod := by
  induction L using Multiset.induction_on generalizing p q with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, associated_one_iff_isUnit,
      IsUnit.mul_iff] at h
    exact ⟨0, le_rfl, by simpa using h.1, by simpa using h.2⟩
  | cons a L ih =>
    have ha : Prime (f a) := hL a (Multiset.mem_cons_self a L)
    have hL' : ∀ i ∈ L, Prime (f i) := fun i hi ↦ hL i (Multiset.mem_cons_of_mem hi)
    rw [Multiset.map_cons, Multiset.prod_cons] at h
    rcases ha.dvd_or_dvd ((dvd_mul_right _ _).trans h.symm.dvd) with ⟨p', rfl⟩ | ⟨q', rfl⟩
    · rw [mul_assoc] at h
      obtain ⟨I, hI, hp, hq⟩ := ih hL' (Associated.of_mul_left h (Associated.refl _) ha.ne_zero)
      refine ⟨a ::ₘ I, Multiset.cons_le_cons a hI, ?_, ?_⟩
      · simpa using hp.mul_left (f a)
      · simpa using hq
    · rw [mul_left_comm] at h
      obtain ⟨I, hI, hp, hq⟩ := ih hL' (Associated.of_mul_left h (Associated.refl _) ha.ne_zero)
      refine ⟨I, hI.trans (Multiset.le_cons_self L a), hp, ?_⟩
      rw [Multiset.cons_sub_of_le a hI]
      simpa using hq.mul_left (f a)

namespace MvPolynomial

open _root_.MvPolynomial Finsupp

section Kronecker

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S]

















end Kronecker

section Proportional

variable {R : Type*} [CommRing R] [IsDomain R] {s : ℕ}



variable [UniqueFactorizationMonoid R]



end Proportional

section Reduction

variable {R K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field K]
  {s : ℕ}









end Reduction

end MvPolynomial

end POLY

end
