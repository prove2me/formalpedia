-- Prove2me | solution 1 for POLY.MvPolynomial.exists_scaleRoots_mem_lifts
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:18:14.032686+00:00
-- url     : https://prove2.me/submissions/2bb06d0f-5f66-4980-8151-21870b025456

import Definitions.hex_78.hex_8e.Def_TauCeti_NumberTheory_ArithmeticDirichletSeries_NaturalDensity
import Definitions.hex_87.hex_3c.Def_TauCeti_NumberTheory_Chebotarev_FrobeniusPrimeSet
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Int.ModEq
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Order.Field
import Definitions.hex_54.hex_16.Def_FourCubesMinimum_ChebotarevBridge
import Definitions.hex_a7.hex_56.Def_FourCubesMinimum_POLY_Irreducibility_HilbertProgression
import Definitions.hex_40.hex_37.Def_FourCubesMinimum_POLY_Irreducibility_HilbertResolvent
import Definitions.hex_e4.hex_8e.Def_FourCubesMinimum_POLY_Irreducibility_HilbertIntegral
import Definitions.hex_82.hex_a6.Def_FourCubesMinimum_POLY_Irreducibility_HilbertKronecker
import Definitions.hex_ee.hex_b1.Def_FourCubesMinimum_POLY_Irreducibility_Hilbert

set_option autoImplicit false


section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
Adapted for the Prove2Me environment on Lean 4.33.1.
-/


/-!
# Hilbert's irreducibility theorem

Let `K` be a number field (for instance `ℚ`). Hilbert's irreducibility theorem (synopsis item
5.10) states: if `F₁, …, F_h ∈ K[t₁, …, t_r, x₁, …, x_s]` are irreducible, none of them lying
in `K[t₁, …, t_r]`, and `F₀ ∈ K[t₁, …, t_r]` is nonzero, then there are an integer `a ≥ 1` and
`b ∈ ℤ^r` such that for every `t* ∈ ℤ^r` with `t* ≡ b (mod a)` one has `F₀(t*) ≠ 0` and every
specialization `F_j(t*, x₁, …, x_s)` is irreducible in `K[x₁, …, x_s]`. In particular, an
irreducible `F ∈ K[t][x]` of positive degree in `x` has `F(t₀, x)` irreducible in `K[x]` for
infinitely many integers `t₀`.

The polynomials in the variables `t` and `x` are written as polynomials in the variables
`Fin r ⊕ Fin s`, the left summand carrying the parameters `t` and the right summand the
variables `x`; "not in `K[t₁, …, t_r]`" means not in the image of `MvPolynomial.rename Sum.inl`.
The specialization `t ↦ t*` is `POLY.MvPolynomial.specialize`.

## Main definitions

* `POLY.MvPolynomial.specialize t`: the substitution of the values `t` for the left variables
  of a polynomial in the variables `ι ⊕ κ`.
* `POLY.MvPolynomial.sumUniqueAlgEquiv`: polynomials in the variables `ι ⊕ κ`, `κ` a singleton,
  as polynomials in one variable over polynomials in the variables `ι`.
* `POLY.MvPolynomial.sumAlgEquivRight`: polynomials in the variables `ι ⊕ κ` as polynomials in
  the variables `κ` over polynomials in the variables `ι`.
* `POLY.MvPolynomial.paramAffineSubst`: the affine substitution `t_i ↦ v_i + u t_i` of the
  parameters.
* `POLY.MvPolynomial.WeakHilbertProperty K r`: every monic irreducible `H ∈ K[t₁, …, t_r][y]`
  has an irreducible specialization `H(t₀, y)` with `t₀ ∈ ℤ^r`.
* `POLY.MvPolynomial.finTwoAlgEquiv`: polynomials in two variables as `R[X][X]`.

## Main results

* `POLY.MvPolynomial.exists_prime_forall_not_isRoot_map_eval`: Schinzel's Lemma 2, the absence
  of roots of the specializations of an irreducible monic polynomial on a residue class modulo
  a prime.
* `POLY.MvPolynomial.weakHilbertProperty`: the weak Hilbert property for every number of
  parameters.
* `POLY.MvPolynomial.holdsOnSubprogressions_forall_not_isRoot_map_eval`: the absence of roots
  of the specializations of a monic polynomial without a root in `K(t₁, …, t_r)`.
* `POLY.MvPolynomial.holdsOnProgression_irreducible_map_eval`: the theorem for a single
  polynomial in one variable `x`.
* `POLY.MvPolynomial.holdsOnSubprogressions_irreducible_specialize`: a single polynomial in
  several variables `x` has irreducible specializations on a subprogression of every
  progression.
* `POLY.MvPolynomial.exists_forall_irreducible_specialize`: Hilbert's irreducibility theorem
  over a number field, with an arithmetic progression of specializations.
* `POLY.Polynomial.infinite_setOf_irreducible_map_eval`: the one-parameter, one-variable
  consequence.

## Implementation notes

Everything is reduced to the weak Hilbert property for one parameter
(`POLY.Polynomial.exists_irreducible_map_evalRingHom`, in `POLY.Irreducibility.HilbertIntegral`:
a monic irreducible `F ∈ K[t][x]` has an irreducible specialization `F(t₀, x)` with `t₀ ∈ ℤ`,
proved by a `𝔭`-adic form of Dörge's argument). The theorems along the chain are first proved
for a field with the weak Hilbert property for `r` parameters
(`POLY.MvPolynomial.WeakHilbertProperty`), and the property is then proved by induction on
`r`.

* Schinzel's Lemma 2 (p. 299) follows from the weak Hilbert property; Schinzel instead counts
  points modulo primes of degree one (Theorem F2, p. 504, the Lang–Weil estimate). An
  irreducible specialization `H(t₀, y)` of degree greater than one, scaled to be integral, has
  no root modulo some prime `𝔭` of `𝓞_K` outside any finite set: by Jordan's lemma some
  element of its Galois group fixes no root, and by the Chebotarev density theorem of TauCeti
  (`NumberField.Chebotarev.infinite_frobeniusPrimeSet`) it is a Frobenius element at
  infinitely many primes (`POLY.Polynomial.exists_notMem_forall_eval_notMem`). Then
  `H(t*, y)` has no root in `K` for `t* ≡ t₀` modulo the prime number below `𝔭`.
* The weak Hilbert property for `r + 1` parameters follows from the full theorem for `r`
  parameters and two variables, which gives `c ∈ ℤ^r` with `H(t₁, c, y)` irreducible in
  `K[t₁, y]`, and from the property for one parameter applied to `H(t₁, c, y)`.

* For an irreducible `F ∈ K[t₁, …, t_r][x]` of positive degree in `x`, the integral
  normalization of `F` is monic and irreducible over `K(t₁, …, t_r)`, and the resolvent
  reduction (`POLY.Polynomial.exists_monic_resolvent`) yields a monic polynomial without a root
  in `K(t₁, …, t_r)` whose specializations without a root in `K` certify the irreducibility of
  the specializations of `F`; the vanishing of the leading coefficient is detected by the roots
  of `y² - l² t₁`.
* Schinzel's Lemma 2 gives, for each irreducible monic factor of degree greater than one, a
  residue class modulo a prime not dividing a given modulus; the Chinese remainder theorem
  places it inside any given progression.

* An affine substitution `t ↦ b + a t` of the parameters preserves irreducibility, so a
  polynomial with irreducible specializations on some progression has them on a subprogression
  of every progression; refining progressions successively handles finitely many conditions
  (`POLY.HoldsOnSubprogressions`).
* The condition `F₀(t*) ≠ 0` is the irreducibility of the specialization of the irreducible
  polynomial `F₀(t) x + 1`.
* Kronecker's substitution reduces several variables `x₁, …, x_s` to one
  (`POLY.MvPolynomial.holdsOnSubprogressions_irreducible_map`).

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Definition 21 and Theorem 46, p. 298 (finite extensions of `ℚ`).
* V. V. Prasolov, *Polynomials*, Springer (2004), Theorem 2.4.1, p. 65 (one polynomial
  `f(t, x)` over `ℚ`), with Dörge's proof on pp. 65–68.
-/

namespace POLY

namespace MvPolynomial
open _root_.MvPolynomial

variable {ι κ R : Type*} [CommSemiring R]













variable [Unique κ]










section Affine

variable {ι κ K : Type*} [Field K]









end Affine

section Reduction

variable {K : Type*} [Field K] {r s : ℕ}











variable [NumberField K]



open scoped NumberField in
/-- A common denominator for a polynomial `H ∈ K[t₁, …, t_r][y]` over a number field: for some
nonzero `s ∈ 𝓞_K` the polynomial `H(t, y)` with roots scaled by `s` has coefficients in
`𝓞_K[t₁, …, t_r]`. -/
theorem _root_.solution (H : Polynomial (MvPolynomial (Fin r) K)) (hH : H.Monic) :
    ∃ s : 𝓞 K, s ≠ 0 ∧ H.scaleRoots (C (algebraMap (𝓞 K) K s)) ∈
      Polynomial.lifts (MvPolynomial.map (algebraMap (𝓞 K) K)) := by
  classical
  obtain ⟨⟨b, hb⟩, hbint⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (𝓞 K)) (H.support.biUnion fun k ↦ (H.coeff k).coeffs)
  refine ⟨b, nonZeroDivisors.ne_zero hb, ?_⟩
  set s := algebraMap (𝓞 K) K b
  set f := MvPolynomial.map (σ := Fin r) (algebraMap (𝓞 K) K)
  have hCs : C s ∈ f.range := ⟨C b, by simp [f, s]⟩
  have hsq (k : ℕ) : C s * H.coeff k ∈ f.range := by
    rw [RingHom.mem_range, ← Set.mem_range, mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, hm, rfl⟩ := mem_coeffs_iff.1 hc
    have hm' := mem_support_iff.1 hm
    rw [coeff_C_mul] at hm' ⊢
    have hmk : (H.coeff k).coeff m ∈ (H.coeff k).coeffs :=
      mem_coeffs_iff.2 ⟨m, mem_support_iff.2 (right_ne_zero_of_mul hm'), rfl⟩
    have hk : k ∈ H.support := Polynomial.mem_support_iff.2 fun h ↦ by simp [h] at hmk
    obtain ⟨a, ha⟩ := hbint _ (Finset.mem_biUnion.2 ⟨k, hk, hmk⟩)
    exact ⟨a, by rw [ha, Algebra.smul_def]⟩
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro k
  rw [Polynomial.coeff_scaleRoots, ← RingHom.coe_range, SetLike.mem_coe]
  rcases lt_or_ge k H.natDegree with hk | hk
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt hk
    rw [show H.natDegree - k = j + 1 by omega, pow_succ, mul_comm (C s ^ j), ← mul_assoc,
      mul_comm (H.coeff k)]
    exact mul_mem (hsq k) (pow_mem hCs j)
  · rw [Nat.sub_eq_zero_of_le hk, pow_zero, mul_one]
    rcases hk.lt_or_eq with hk | hk
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
      exact zero_mem _
    · rw [← hk, hH.coeff_natDegree]
      exact one_mem _

variable [NumberField.Chebotarev.DensityInputs K]



















end Reduction

section Induction

variable {K : Type*} [Field K] {r : ℕ}







variable [NumberField K] [NumberField.Chebotarev.DensityInputs K]



end Induction

end MvPolynomial

namespace MvPolynomial

open _root_.MvPolynomial

section Theorem

variable {K : Type*} [Field K] [NumberField K] [NumberField.Chebotarev.DensityInputs K] {r s : ℕ}





















end Theorem



end MvPolynomial

namespace Polynomial

open _root_.Polynomial



end Polynomial

end POLY

end
