-- Prove2me | solution 1 for POLY.hilbert_prime_avoiding_int_poly
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:09:52.625431+00:00
-- url     : https://prove2.me/submissions/c532262b-bdde-4098-b516-d62147ce3f82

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
import Theorems.hex_7c.hex_b0.Thm_POLY_MvPolynomial_WeakHilbertProperty_holdsOnSubprogressions_eval_ne_zero
import Theorems.hex_64.hex_65.Thm_POLY_MvPolynomial_WeakHilbertProperty_holdsOnSubprogressions_irreducible_map_eval
import Theorems.hex_a3.hex_81.Thm_POLY_MvPolynomial_WeakHilbertProperty_succ
import Theorems.hex_55.hex_1d.Thm_POLY_MvPolynomial_exists_scaleRoots_mem_lifts
import Theorems.hex_e7.hex_e0.Thm_POLY_MvPolynomial_weakHilbertProperty_zero
import Theorems.hex_78.hex_b6.Thm_POLY_Polynomial_exists_irreducible_map_evalRingHom
import Theorems.hex_80.hex_07.Thm_POLY_Polynomial_exists_notMem_forall_eval_notMem

set_option autoImplicit false


section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
-/



/-!
# Properties of integer points holding on arithmetic progressions

A property `P` of points of `ℤ^r` *holds on a progression* if it holds at every `t ≡ b (mod a)`
for some `a ≥ 1` and `b ∈ ℤ^r`, and *holds on subprogressions* if every arithmetic progression
contains one on which it holds. The second notion is stable under finite conjunctions, which is
how the conditions in Hilbert's irreducibility theorem are combined.

## Main definitions

* `POLY.HoldsOnProgression P`: `P` holds on an arithmetic progression.
* `POLY.HoldsOnSubprogressions P`: every arithmetic progression contains one on which `P` holds.

## Main results

* `POLY.holdsOnSubprogressions_forall_mem`: finitely many properties holding on
  subprogressions hold together on subprogressions.
* `POLY.holdsOnSubprogressions_of_forall`: a property whose pullbacks along all affine maps
  `t ↦ b + a t` hold on progressions holds on subprogressions.
-/


namespace POLY

section Progression

variable {r : ℕ}





/-- A property holding on a subprogression of every progression holds on a progression. -/
private theorem HoldsOnSubprogressions.holdsOnProgression {P : (Fin r → ℤ) → Prop}
    (hP : HoldsOnSubprogressions P) : HoldsOnProgression P := by
  obtain ⟨a, ha, -, b, -, h⟩ := hP 1 le_rfl 0
  exact ⟨a, ha, b, h⟩



/-- Two properties holding on subprogressions of every progression hold together on
subprogressions of every progression. -/
private theorem HoldsOnSubprogressions.and {P Q : (Fin r → ℤ) → Prop}
    (hP : HoldsOnSubprogressions P) (hQ : HoldsOnSubprogressions Q) :
    HoldsOnSubprogressions fun t ↦ P t ∧ Q t := by
  intro a ha b
  obtain ⟨a₁, ha₁, hdvd₁, b₁, hb₁, h₁⟩ := hP a ha b
  obtain ⟨a₂, ha₂, hdvd₂, b₂, hb₂, h₂⟩ := hQ a₁ ha₁ b₁
  refine ⟨a₂, ha₂, hdvd₁.trans hdvd₂, b₂,
    fun i ↦ ((hb₂ i).of_dvd (Int.natCast_dvd_natCast.2 hdvd₁)).trans (hb₁ i),
    fun t ht ↦ ⟨h₁ t fun i ↦ ((ht i).of_dvd (Int.natCast_dvd_natCast.2 hdvd₂)).trans (hb₂ i),
      h₂ t ht⟩⟩







end Progression

end POLY

end

section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
Adapted for the Prove2Me environment on Lean 4.33.1.
-/


/-!
# Irreducible polynomials without roots modulo infinitely many primes

Let `K` be a number field and let `f ∈ 𝓞_K[x]` be monic, irreducible over `K` and of degree
greater than one. Then `f` has no root modulo infinitely many primes `𝔭` of `𝓞_K`: no `w ∈ 𝓞_K`
has `f(w) ∈ 𝔭`. By Jordan's lemma the Galois group of the splitting field `L` of `f`, acting
transitively on the roots, contains an element `σ` fixing no root; by the Chebotarev density
theorem `σ` is a Frobenius element at a prime `𝔔` of `𝓞_L` above infinitely many primes `𝔭`. If
`f(w) ∈ 𝔭`, then `w ≡ α (mod 𝔔)` for a root `α`, hence `w ≡ σ α (mod 𝔔)`, and `α - σ α ∈ 𝔔`;
this happens only for the finitely many `𝔭` dividing the norm of the product of the differences
of distinct roots.

## Main results

* `POLY.exists_forall_smul_ne`: **Jordan's lemma**, a finite group acting transitively on a
  finite set with more than one element contains an element without fixed points.
* `POLY.Polynomial.irreducible_scaleRoots`: scaling the roots of an irreducible polynomial over
  a field by a nonzero element preserves irreducibility.
* `POLY.Polynomial.exists_notMem_forall_eval_notMem`: an irreducible monic polynomial over
  `𝓞_K` of degree greater than one has no root modulo some prime not containing a given nonzero
  element.

The Chebotarev density theorem is TauCeti's `NumberField.Chebotarev.hia_infinite_frobeniusPrimeSet`.

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Section 4.4 (Hilbert's irreducibility theorem over number fields, with arithmetic
  progressions), where the corresponding step uses reduction modulo primes of degree one.
* J.-P. Serre, *On a theorem of Jordan*, Bull. Amer. Math. Soc. 40 (2003), 429–440, Theorem 1.
-/

open Polynomial IsDedekindDomain
open scoped NumberField

namespace POLY



/-- A prime ideal containing the image of a nonzero natural number contains the image of a prime
number. -/
private theorem exists_prime_natCast_mem {R : Type*} [CommRing R] {P : Ideal R} [hP : P.IsPrime]
    {n : ℕ} (hn : n ≠ 0) (h : (n : R) ∈ P) : ∃ p : ℕ, p.Prime ∧ (p : R) ∈ P := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl hn
  | one => exact absurd ((Ideal.eq_top_iff_one P).2 (by simpa using h)) hP.ne_top
  | prime p hp => exact ⟨p, hp, h⟩
  | mul a b iha ihb =>
    rw [Nat.cast_mul] at h
    rcases hP.mem_or_mem h with h | h
    · exact iha (left_ne_zero_of_mul hn) h
    · exact ihb (right_ne_zero_of_mul hn) h

namespace Polynomial

/-- Scaling the roots of an irreducible polynomial over a field by a nonzero element preserves
irreducibility. -/
private theorem irreducible_scaleRoots {F : Type*} [Field F] {p : F[X]} (hp : Irreducible p) {s : F}
    (hs : s ≠ 0) : Irreducible (p.scaleRoots s) := by
  have hback (q : F[X]) : (q.scaleRoots s).scaleRoots s⁻¹ = q := by
    rw [← scaleRoots_mul, mul_inv_cancel₀ hs, scaleRoots_one]
  have hunit (q : F[X]) (r : F) : IsUnit (q.scaleRoots r) ↔ IsUnit q := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, Polynomial.isUnit_iff_degree_eq_zero,
      degree_scaleRoots]
  refine ⟨fun h ↦ hp.not_isUnit ((hunit _ _).1 h), fun u v huv ↦ ?_⟩
  have := congrArg (·.scaleRoots s⁻¹) huv
  simp only [hback, mul_scaleRoots_of_noZeroDivisors] at this
  exact (hp.isUnit_or_isUnit this).imp (hunit u _).1 (hunit v _).1



variable {K : Type*} [Field K] [NumberField K]



end Polynomial

end POLY

end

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

variable (K) in
/-- The **weak Hilbert property** of a number field `K`, for every number `r` of parameters, by
induction on `r` from the case of one parameter
(`POLY.Polynomial.exists_irreducible_map_evalRingHom`). -/
private theorem weakHilbertProperty (r : ℕ) : WeakHilbertProperty K r := by
  induction r with
  | zero => exact weakHilbertProperty_zero
  | succ r ih => exact ih.succ fun _ hG hirr ↦
      POLY.Polynomial.exists_irreducible_map_evalRingHom hG hirr













/-- An irreducible `F ∈ K[t₁, …, t_r][x]` of positive degree in `x` has irreducible
specializations `F(t*, x)` on a subprogression of every progression. -/
private theorem holdsOnSubprogressions_irreducible_map_eval {F : Polynomial (MvPolynomial (Fin r) K)}
    (hF : Irreducible F) (hdeg : 0 < F.natDegree) :
    HoldsOnSubprogressions fun t : Fin r → ℤ ↦
      Irreducible (F.map (eval fun i ↦ (t i : K))) :=
  (weakHilbertProperty K r).holdsOnSubprogressions_irreducible_map_eval hF hdeg

/-- A nonzero polynomial `F₀ ∈ K[t₁, …, t_r]` does not vanish on a subprogression of every
progression: `F₀ x + 1` is irreducible, and its specialization at a zero of `F₀` is `1`. -/
private theorem holdsOnSubprogressions_eval_ne_zero {F₀ : MvPolynomial (Fin r) K} (hF₀ : F₀ ≠ 0) :
    HoldsOnSubprogressions fun t : Fin r → ℤ ↦ eval (fun i ↦ (t i : K)) F₀ ≠ 0 :=
  (weakHilbertProperty K r).holdsOnSubprogressions_eval_ne_zero hF₀



end Theorem



end MvPolynomial

namespace Polynomial

open _root_.Polynomial



end Polynomial

end POLY

end

section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Original author: Bastiaan J Braams.
Adapted from POLY.Irreducibility.Hilbert to preserve a specified nonzero residue.
-/

open MvPolynomial
open scoped NumberField

namespace POLY

/-- The Hilbert residue class can also satisfy a specified integral
polynomial nonvanishing condition modulo the fresh prime. -/
theorem _root_.solution [NumberField.Chebotarev.DensityInputs ℚ] {n : ℕ}
    (Q : Polynomial (MvPolynomial (Fin n) ℚ)) (hQ : Q.Monic)
    (hirr : Irreducible Q) (hdeg : 1 < Q.natDegree)
    (G : MvPolynomial (Fin n) ℤ) (hG : G ≠ 0) (N : ℕ) (hN : N ≠ 0) :
    ∃ (p : ℕ) (a : Fin n → ℤ), p.Prime ∧ ¬ p ∣ N ∧ ¬ (p : ℤ) ∣ G.eval a ∧
      ∀ (s : Fin n → ℤ), (∀ i, s i ≡ a i [ZMOD (p : ℤ)]) →
        ∀ z : ℚ, (Q.map (eval (fun i => (s i : ℚ)))).eval z ≠ 0 := by
  set A := 𝓞 ℚ
  let g := MvPolynomial.map (Int.castRingHom ℚ) G
  have hg : g ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ Int.cast_injective)).mpr hG
  obtain ⟨m,_,t₀,ht⟩ :=
    ((POLY.MvPolynomial.holdsOnSubprogressions_irreducible_map_eval hirr (by omega)).and
      (POLY.MvPolynomial.holdsOnSubprogressions_eval_ne_zero hg)).holdsOnProgression
  obtain ⟨ht₀,hg₀⟩ := ht t₀ fun _ => Int.ModEq.refl _
  have hG₀ : G.eval t₀ ≠ 0 := by
    intro hz
    apply hg₀
    rw [show MvPolynomial.eval (fun i => (t₀ i : ℚ)) g = (G.eval t₀ : ℚ) from
      (MvPolynomial.eval_map _ _ _).trans (MvPolynomial.eval₂_comp (Int.castRingHom ℚ) t₀ G).symm,
      hz,Int.cast_zero]
  obtain ⟨b,hb,hlift⟩ := POLY.MvPolynomial.exists_scaleRoots_mem_lifts Q hQ
  set a := algebraMap A ℚ b
  have ha : a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A ℚ)).mpr hb
  obtain ⟨P,hP,hPd,hPm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift
    ((Polynomial.monic_scaleRoots_iff _).mpr hQ)
  let F (s : Fin n → ℤ) : Polynomial A := P.map (eval fun i => (s i : A))
  have hFm (s : Fin n → ℤ) : (F s).Monic := hPm.map _
  have hF (s : Fin n → ℤ) : (F s).map (algebraMap A ℚ) =
      (Q.map (eval fun i => (s i : ℚ))).scaleRoots a := by
    have he : (algebraMap A ℚ).comp (eval fun i => (s i : A)) =
        (eval fun i => (s i : ℚ)).comp (MvPolynomial.map (algebraMap A ℚ)) := by
      ext <;> simp [A, map_intCast]
    dsimp only [F]
    rw [Polynomial.map_map,he,← Polynomial.map_map,hP,Polynomial.map_scaleRoots _ _ _
      (by simp [hQ.leadingCoeff]),eval_C]
  have hFd : 1 < (F t₀).natDegree := by
    change 1 < (P.map (eval fun i => (t₀ i : A))).natDegree
    rwa [hPm.natDegree_map,hPd,Polynomial.natDegree_scaleRoots]
  have hFi : Irreducible ((F t₀).map (algebraMap A ℚ)) := by
    rw [hF]
    exact POLY.Polynomial.irreducible_scaleRoots ht₀ ha
  obtain ⟨𝔭,hc𝔭,h𝔭⟩ := POLY.Polynomial.exists_notMem_forall_eval_notMem (hFm t₀) hFi hFd
    (c := (N : A) * (G.eval t₀ : A)) (mul_ne_zero (Nat.cast_ne_zero.mpr hN) (Int.cast_ne_zero.mpr hG₀))
  obtain ⟨p,hp,hp𝔭⟩ := POLY.exists_prime_natCast_mem (P := 𝔭.asIdeal)
    (n := Ideal.absNorm 𝔭.asIdeal) (by rw [Ne,Ideal.absNorm_eq_zero_iff]; exact 𝔭.ne_bot)
    (Ideal.absNorm_mem _)
  refine ⟨p,t₀,hp,?_,?_,fun t ht z hz => ?_⟩
  · rintro ⟨j,hj⟩
    apply hc𝔭
    rw [hj,Nat.cast_mul]
    exact 𝔭.asIdeal.mul_mem_right _ (𝔭.asIdeal.mul_mem_right _ hp𝔭)
  · rintro ⟨j,hj⟩
    apply hc𝔭
    rw [hj,Int.cast_mul,Int.cast_natCast]
    exact 𝔭.asIdeal.mul_mem_left _ (𝔭.asIdeal.mul_mem_right _ hp𝔭)
  have h1 : ((F t).map (algebraMap A ℚ)).IsRoot (a*z) := by
    rw [hF,Polynomial.IsRoot,Polynomial.eval]
    exact Polynomial.scaleRoots_eval₂_eq_zero (RingHom.id ℚ) hz
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (⟨F t,hFm t,by rw [← Polynomial.eval_map]; exact h1⟩ : IsIntegral A (a*z))
  have hw0 : (F t).eval w = 0 := IsFractionRing.injective A ℚ (by
    rw [map_zero,← Polynomial.eval₂_at_apply,← Polynomial.eval_map,hw]
    exact h1)
  have he : (Ideal.Quotient.mk 𝔭.asIdeal).comp (eval fun i => (t i : A)) =
      (Ideal.Quotient.mk 𝔭.asIdeal).comp (eval fun i => (t₀ i : A)) := by
    refine MvPolynomial.ringHom_ext (fun _ => by simp) fun i => ?_
    obtain ⟨k,hk⟩ := (ht i).symm.dvd
    simp only [RingHom.coe_comp,Function.comp_apply,eval_X,Ideal.Quotient.eq]
    rw [← Int.cast_sub,hk,Int.cast_mul,Int.cast_natCast]
    exact 𝔭.asIdeal.mul_mem_right _ hp𝔭
  have hkey (s : Fin n → ℤ) : Ideal.Quotient.mk 𝔭.asIdeal ((F s).eval w) =
      (P.map ((Ideal.Quotient.mk 𝔭.asIdeal).comp (eval fun i => (s i : A)))).eval
        (Ideal.Quotient.mk 𝔭.asIdeal w) := by
    conv_rhs => rw [← Polynomial.map_map,Polynomial.eval_map,Polynomial.eval₂_at_apply]
  refine h𝔭 w (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  rw [hkey,← he,← hkey,hw0,map_zero]

end POLY

end
