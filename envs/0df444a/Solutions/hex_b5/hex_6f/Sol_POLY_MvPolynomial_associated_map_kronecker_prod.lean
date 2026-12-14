-- Prove2me | solution 1 for POLY.MvPolynomial.associated_map_kronecker_prod
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:53:24.989501+00:00
-- url     : https://prove2.me/submissions/3ddb62a4-88d3-4219-9902-846501a7aa87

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



variable [UniqueFactorizationMonoid R]



end Proportional

section Reduction

variable {R K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field K]
  {s : ℕ}



omit [IsDomain R] in
/-- If the leading coefficient of the Kronecker substitution `G` of `F` survives `ψ`, then the
image of `G` under `ψ` is associated to the product of the images of its irreducible factors
of positive degree. -/
theorem _root_.solution (ψ : R →+* K) (e : Fin s → ℕ)
    {F : MvPolynomial (Fin s) R} (hlc : ψ (kronecker e F).leadingCoeff ≠ 0) :
    Associated ((kronecker e F).map ψ) (((kroneckerFactors e F).map (Polynomial.map ψ)).prod) := by
  classical
  set G := kronecker e F
  have hG0 : G ≠ 0 := fun h ↦ hlc (by simp [h])
  have hGt0 : G.map ψ ≠ 0 := fun h ↦ hlc (by
    rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, h, Polynomial.coeff_zero])
  have h1 := ((UniqueFactorizationMonoid.factors_prod hG0).map (Polynomial.mapRingHom ψ)).symm
  rw [Polynomial.coe_mapRingHom, Polynomial.map_multiset_prod,
    ← Multiset.filter_add_not (0 < ·.natDegree) (UniqueFactorizationMonoid.factors G),
    Multiset.map_add, Multiset.prod_add] at h1
  refine h1.trans ((associated_mul_isUnit_left_iff ?_).2 (Associated.refl _))
  rw [← Multiset.prod_toList]
  refine List.prod_isUnit fun g' hg' ↦ ?_
  obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_toList.1 hg')
  obtain ⟨hgG, hg0⟩ := Multiset.mem_filter.1 hg
  have hdvd : g.map ψ ∣ G.map ψ :=
    Polynomial.map_dvd ψ (UniqueFactorizationMonoid.dvd_of_mem_factors hgG)
  have hne : g.map ψ ≠ 0 := fun h ↦ hGt0 (zero_dvd_iff.1 (h ▸ hdvd))
  rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.degree_eq_natDegree hne]
  have := Polynomial.natDegree_map_le (f := ψ) (p := g)
  have := not_lt.1 hg0
  exact_mod_cast (by omega : (g.map ψ).natDegree = 0)





end Reduction

end MvPolynomial

end POLY

end
