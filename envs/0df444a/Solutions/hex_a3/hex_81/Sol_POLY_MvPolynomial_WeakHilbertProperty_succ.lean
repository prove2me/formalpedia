-- Prove2me | solution 1 for POLY.MvPolynomial.WeakHilbertProperty.succ
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:08:33.358214+00:00
-- url     : https://prove2.me/submissions/cf7cea6d-68fc-404f-a859-2d4f140a1394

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
import Theorems.hex_a7.hex_89.Thm_POLY_MvPolynomial_holdsOnSubprogressions_irreducible_map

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





/-- `finTwoAlgEquiv` commutes with ring homomorphisms of the coefficients. -/
private theorem finTwoAlgEquiv_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : MvPolynomial (Fin 2) R) :
    finTwoAlgEquiv S (map f p) = (finTwoAlgEquiv R p).map (Polynomial.mapRingHom f) := by
  have : (finTwoAlgEquiv S : MvPolynomial (Fin 2) S →+* _).comp (map f) =
      (Polynomial.mapRingHom (Polynomial.mapRingHom f)).comp (finTwoAlgEquiv R : _ →+* _) := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun i ↦ ?_
    · simp [finTwoAlgEquiv, finSuccEquiv_apply]
    · fin_cases i
      · simp [finTwoAlgEquiv, finSuccEquiv_X_zero]
      · have hS : finSuccEquiv S 1 (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
        have hR : finSuccEquiv R 1 (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
        simp [finTwoAlgEquiv, hS, hR]
  exact congr($this p)

variable [NumberField K] [NumberField.Chebotarev.DensityInputs K]

/-- The weak Hilbert property for `r + 1` parameters follows from Hilbert's irreducibility
theorem for `r` parameters and two variables, which rests on the weak Hilbert property for `r`
parameters, together with the weak Hilbert property for one parameter in the form of polynomials
in `K[t][y]`: specialize `t₂, …, t_{r+1}` keeping `H` irreducible in `K[t₁, y]`, then `t₁`. -/
theorem _root_.solution (hW : WeakHilbertProperty K r)
    (h₁ : ∀ G : Polynomial (Polynomial K), G.Monic → Irreducible G →
      ∃ u : ℤ, Irreducible (G.map (Polynomial.evalRingHom (u : K)))) :
    WeakHilbertProperty K (r + 1) := by
  intro H hH hirr
  set R := MvPolynomial (Fin r) K
  set H₂ : Polynomial (Polynomial R) :=
    H.map (finSuccEquiv K r : MvPolynomial (Fin (r + 1)) K →+* Polynomial R)
  obtain ⟨F, hFH⟩ : ∃ F, finTwoAlgEquiv R F = H₂ := (finTwoAlgEquiv R).surjective H₂
  have hF : Irreducible F := by
    have : Irreducible H₂ := by simpa using hirr.map (Polynomial.mapAlgEquiv (finSuccEquiv K r))
    rw [← hFH] at this
    exact (MulEquiv.irreducible_iff (finTwoAlgEquiv R)).1 this
  have hH0 : H.natDegree ≠ 0 := fun h ↦ hirr.not_isUnit (by
    rw [Polynomial.eq_one_of_monic_natDegree_zero hH h]
    exact isUnit_one)
  have hF0 : 0 < F.totalDegree := by
    refine Nat.pos_of_ne_zero fun h ↦ hH0 ?_
    obtain ⟨a, ha⟩ : ∃ a, F = C a := ⟨_, totalDegree_eq_zero_iff_eq_C.1 h⟩
    have hC : H₂ = Polynomial.C (Polynomial.C a) := by
      rw [← hFH, ha, ← algebraMap_eq, AlgEquiv.commutes]
      rfl
    rw [← hH.natDegree_map (finSuccEquiv K r : MvPolynomial (Fin (r + 1)) K →+* Polynomial R)]
    exact (congrArg Polynomial.natDegree hC).trans (Polynomial.natDegree_C _)
  obtain ⟨a, -, c, hc⟩ := (holdsOnSubprogressions_irreducible_map
    (fun t : Fin r → ℤ ↦ eval fun i ↦ (t i : K))
    (fun _ h ↦ hW.holdsOnSubprogressions_eval_ne_zero h)
    (fun _ hg hd ↦ hW.holdsOnSubprogressions_irreducible_map_eval hg hd) hF hF0).holdsOnProgression
  set G := H₂.map (Polynomial.mapRingHom (eval fun i ↦ (c i : K)))
  have hG : Irreducible G := by
    have := (hc c fun i ↦ Int.ModEq.refl _).map (finTwoAlgEquiv K)
    rwa [finTwoAlgEquiv_map, hFH] at this
  obtain ⟨u, hu⟩ := h₁ G ((hH.map _).map _) hG
  refine ⟨Fin.cons u c, ?_⟩
  have hfun : (fun i ↦ (((Fin.cons u c : Fin (r + 1) → ℤ) i : ℤ) : K)) =
      (Fin.cons (u : K) fun i ↦ (c i : K) : Fin (r + 1) → K) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  have : H.map (eval fun i ↦ (((Fin.cons u c : Fin (r + 1) → ℤ) i : ℤ) : K)) =
      G.map (Polynomial.evalRingHom (u : K)) := by
    simp only [G, H₂, Polynomial.map_map]
    congr 1
    refine RingHom.ext fun q ↦ ?_
    rw [hfun, eval_eq_eval_mv_eval']
    rfl
  rwa [this]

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
