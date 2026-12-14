-- Prove2me | solution 1 for POLY.MvPolynomial.totalDegree_eq_zero_or_exists_coeff_mul_sub_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:54:19.493329+00:00
-- url     : https://prove2.me/submissions/84279637-2e24-4f2d-a260-6c73b15a74e2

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



namespace MvPolynomial

open _root_.MvPolynomial Finsupp

section Kronecker

variable {σ R S : Type*} [CommSemiring R] [CommSemiring S]

















end Kronecker

section Proportional

variable {R : Type*} [CommRing R] [IsDomain R] {s : ℕ}

/-- In a domain, a divisor of a nonzero polynomial has at most its total degree. -/
private theorem totalDegree_le_of_dvd {p q : MvPolynomial (Fin s) R} (h : p ∣ q) (hq : q ≠ 0) :
    p.totalDegree ≤ q.totalDegree := by
  obtain ⟨k, rfl⟩ := h
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul hq) (right_ne_zero_of_mul hq)]
  exact Nat.le_add_right _ _

variable [UniqueFactorizationMonoid R]

/-- Let `F` be irreducible of positive total degree. For polynomials `A` and `B`, either one of
them is constant, or `F` and `A * B` are not proportional: some `2 × 2` minor of their
coefficients is nonzero. -/
theorem _root_.solution {F : MvPolynomial (Fin s) R}
    (hF : Irreducible F) (hF0 : 0 < F.totalDegree) (A B : MvPolynomial (Fin s) R) :
    (A.totalDegree = 0 ∨ B.totalDegree = 0) ∨
      ∃ α β, F.coeff α * (A * B).coeff β - F.coeff β * (A * B).coeff α ≠ 0 := by
  by_contra! h
  obtain ⟨⟨hA, hB⟩, hD⟩ := h
  obtain ⟨α, hα⟩ : ∃ α, F.coeff α ≠ 0 := ne_zero_iff.1 hF.ne_zero
  have hprop : C (F.coeff α) * (A * B) = C ((A * B).coeff α) * F := by
    ext β
    simp only [coeff_C_mul]
    linear_combination hD α β
  have hA0 : A ≠ 0 := by rintro rfl; simp at hA
  have hB0 : B ≠ 0 := by rintro rfl; simp at hB
  have hw : C ((A * B).coeff α) * F ≠ 0 := by
    rw [← hprop]
    exact mul_ne_zero (C_ne_zero.2 hα) (mul_ne_zero hA0 hB0)
  have hFp : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.1 hF
  have hdvd : F ∣ C (F.coeff α) * A * B := ⟨C ((A * B).coeff α), by rw [mul_assoc, hprop, mul_comm]⟩
  rcases hFp.dvd_or_dvd hdvd with h1 | ⟨g, rfl⟩
  · rcases hFp.dvd_or_dvd h1 with hC | ⟨g, rfl⟩
    · have := totalDegree_le_of_dvd hC (C_ne_zero.2 hα)
      rw [totalDegree_C] at this
      omega
    · have h3 := mul_right_cancel₀ hF.ne_zero
        (show C (F.coeff α) * g * B * F = C (((F * g) * B).coeff α) * F by rw [← hprop]; ring)
      have := totalDegree_le_of_dvd (Dvd.intro_left _ h3) (left_ne_zero_of_mul hw)
      rw [totalDegree_C] at this
      omega
  · have h3 := mul_right_cancel₀ hF.ne_zero
      (show C (F.coeff α) * g * A * F = C ((A * (F * g)).coeff α) * F by rw [← hprop]; ring)
    have := totalDegree_le_of_dvd (Dvd.intro_left _ h3) (left_ne_zero_of_mul hw)
    rw [totalDegree_C] at this
    omega

end Proportional

section Reduction

variable {R K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field K]
  {s : ℕ}









end Reduction

end MvPolynomial

end POLY

end
