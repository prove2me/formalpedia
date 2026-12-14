-- Prove2me | solution 1 for POLY.MvPolynomial.WeakHilbertProperty.holdsOnSubprogressions_eval_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:07:02.410996+00:00
-- url     : https://prove2.me/submissions/da2642ad-878f-4b0f-ad04-b033cef766e1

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
import Theorems.hex_31.hex_4d.Thm_POLY_MvPolynomial_WeakHilbertProperty_holdsOnProgression_irreducible_map_eval
import Theorems.hex_96.hex_a4.Thm_POLY_holdsOnSubprogressions_of_forall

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







/-- `HoldsOnSubprogressions` is monotone in the property. -/
private theorem HoldsOnSubprogressions.mono {P Q : (Fin r → ℤ) → Prop}
    (hP : HoldsOnSubprogressions P) (hPQ : ∀ t, P t → Q t) : HoldsOnSubprogressions Q := by
  intro a ha b
  obtain ⟨a', ha', hdvd, b', hb', h⟩ := hP a ha b
  exact ⟨a', ha', hdvd, b', hb', fun t ht ↦ hPQ t (h t ht)⟩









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





/-- The specialization at `t` sends the parameter variable `inl i` to the constant `t i`. -/
@[simp]
private theorem specialize_X_inl (t : ι → R) (i : ι) :
    specialize (κ := κ) t (X (Sum.inl i)) = C (t i) := by
  simp [specialize]

/-- The specialization at `t` keeps the variable `inr k`. -/
@[simp]
private theorem specialize_X_inr (t : ι → R) (k : κ) :
    specialize t (X (Sum.inr k) : MvPolynomial (ι ⊕ κ) R) = X k := by
  simp [specialize]

/-- The specialization of a polynomial in the parameters alone is its value at `t`. -/
@[simp]
private theorem specialize_rename_inl (t : ι → R) (p : MvPolynomial ι R) :
    specialize (κ := κ) t (rename Sum.inl p) = C (eval t p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]



variable [Unique κ]

/-- `sumUniqueAlgEquiv` sends the variable `inl i` to the constant `X i`. -/
@[simp]
private theorem sumUniqueAlgEquiv_X_inl (i : ι) :
    sumUniqueAlgEquiv ι κ R (X (Sum.inl i)) = Polynomial.C (X i) := by
  simp [sumUniqueAlgEquiv]

/-- `sumUniqueAlgEquiv` sends the variable `inr k` to the variable `X`. -/
@[simp]
private theorem sumUniqueAlgEquiv_X_inr (k : κ) :
    sumUniqueAlgEquiv ι κ R (X (Sum.inr k)) = Polynomial.X := by
  simp [sumUniqueAlgEquiv]

/-- `sumUniqueAlgEquiv` sends a polynomial in the variables `inl i` to a constant. -/
@[simp]
private theorem sumUniqueAlgEquiv_rename_inl (p : MvPolynomial ι R) :
    sumUniqueAlgEquiv ι κ R (rename Sum.inl p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [sumUniqueAlgEquiv]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- Specialization at `t` corresponds, under `sumUniqueAlgEquiv` and `uniqueAlgEquiv`, to
evaluating the coefficients at `t`. -/
private theorem uniqueAlgEquiv_specialize (t : ι → R) (p : MvPolynomial (ι ⊕ κ) R) :
    uniqueAlgEquiv R κ (specialize t p) = (sumUniqueAlgEquiv ι κ R p).map (eval t) := by
  have : ((uniqueAlgEquiv R κ).toAlgHom.comp (specialize t)) =
      (Polynomial.mapAlgHom (aeval t)).comp (sumUniqueAlgEquiv ι κ R).toAlgHom := by
    ext (i | k) : 1 <;> simp
  simpa using congr($this p)


section Affine

variable {ι κ K : Type*} [Field K]



/-- Specializing after the affine substitution `t ↦ v + u t` is specializing at
`v + u t`. -/
private theorem specialize_affineSubst (u : K) (hu : u ≠ 0) (v : ι → K) (t : ι → K)
    (p : MvPolynomial (ι ⊕ κ) K) :
    specialize t (paramAffineSubst u hu v p) = specialize (fun i ↦ v i + u * t i) p := by
  have : (specialize t).comp (paramAffineSubst (κ := κ) u hu v).toAlgHom =
      specialize (fun i ↦ v i + u * t i) := by
    ext (i | k) : 1 <;> simp [paramAffineSubst, smul_eq_C_mul]
  exact congr($this p)

/-- The inverse of the affine substitution maps polynomials in the parameters alone to
polynomials in the parameters alone. -/
private theorem paramAffineSubst_symm_rename_inl (u : K) (hu : u ≠ 0) (v : ι → K) (p : MvPolynomial ι K) :
    (paramAffineSubst (κ := κ) u hu v).symm (rename Sum.inl p) =
      rename Sum.inl (aeval (fun i ↦ u⁻¹ • (X i - C (v i))) p) := by
  have : (paramAffineSubst (κ := κ) u hu v).symm.toAlgHom.comp (rename Sum.inl) =
      (rename Sum.inl).comp (aeval (fun i ↦ u⁻¹ • (X i - C (v i)))) := by
    ext i : 1
    simp [paramAffineSubst]
  exact congr($this p)

/-- The affine substitution maps a polynomial that is not a polynomial in the parameters alone
to such a polynomial. -/
private theorem paramAffineSubst_notMem_range (u : K) (hu : u ≠ 0) (v : ι → K)
    {p : MvPolynomial (ι ⊕ κ) K} (hp : p ∉ Set.range (rename Sum.inl)) :
    paramAffineSubst u hu v p ∉ Set.range (rename Sum.inl) := by
  rintro ⟨q, hq⟩
  refine hp ⟨aeval (fun i ↦ u⁻¹ • (X i - C (v i))) q, ?_⟩
  rw [← paramAffineSubst_symm_rename_inl u hu v, hq, AlgEquiv.symm_apply_apply]

end Affine

section Reduction

variable {K : Type*} [Field K] {r s : ℕ}

/-- If every irreducible polynomial in `K[t₁, …, t_r, x₁, …, x_s]` that is not a polynomial in
the `t` alone has irreducible specializations on a progression, then each such polynomial has
irreducible specializations on a subprogression of every progression: apply the hypothesis
to the affine substitution `t ↦ b + a t` of the polynomial. -/
private theorem holdsOnSubprogressions_irreducible_specialize_of_holdsOnProgression [CharZero K]
    (hcore : ∀ G : MvPolynomial (Fin r ⊕ Fin s) K, Irreducible G →
      G ∉ Set.range (rename (Sum.inl : Fin r → Fin r ⊕ Fin s)) →
      HoldsOnProgression fun t : Fin r → ℤ ↦ Irreducible (specialize (fun i ↦ (t i : K)) G))
    {F : MvPolynomial (Fin r ⊕ Fin s) K}
    (hF : Irreducible F) (hFx : F ∉ Set.range (rename (Sum.inl : Fin r → Fin r ⊕ Fin s))) :
    HoldsOnSubprogressions fun t : Fin r → ℤ ↦
      Irreducible (specialize (fun i ↦ (t i : K)) F) := by
  refine holdsOnSubprogressions_of_forall fun a ha b ↦ ?_
  have ha0 : (a : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 ha)
  obtain ⟨a₁, ha₁, b₁, h⟩ := hcore _ (hF.map (paramAffineSubst (a : K) ha0 fun i ↦ (b i : K)))
    (paramAffineSubst_notMem_range _ ha0 _ hFx)
  refine ⟨a₁, ha₁, b₁, fun t ht ↦ ?_⟩
  have := h t ht
  simp only [specialize_affineSubst] at this
  simpa using this









variable [NumberField K]





variable [NumberField.Chebotarev.DensityInputs K]









/-- The form of `POLY.MvPolynomial.holdsOnProgression_irreducible_specialize_one` for a field with
the weak Hilbert property for `r` parameters. -/
private theorem WeakHilbertProperty.holdsOnProgression_irreducible_specialize_one
    (hW : WeakHilbertProperty K r) {F : MvPolynomial (Fin r ⊕ Fin 1) K}
    (hF : Irreducible F) (hFx : F ∉ Set.range (rename (Sum.inl : Fin r → Fin r ⊕ Fin 1))) :
    HoldsOnProgression fun t : Fin r → ℤ ↦ Irreducible (specialize (fun i ↦ (t i : K)) F) := by
  set e := sumUniqueAlgEquiv (Fin r) (Fin 1) K
  have hdeg : 0 < (e F).natDegree := by
    refine Nat.pos_of_ne_zero fun h ↦ hFx ⟨(e F).coeff 0, e.injective ?_⟩
    rw [sumUniqueAlgEquiv_rename_inl]
    exact (Polynomial.eq_C_of_natDegree_eq_zero h).symm
  obtain ⟨a, ha, b, h⟩ := hW.holdsOnProgression_irreducible_map_eval (hF.map e) hdeg
  refine ⟨a, ha, b, fun t ht ↦ ?_⟩
  beta_reduce
  rw [← MulEquiv.irreducible_iff (uniqueAlgEquiv K (Fin 1)), uniqueAlgEquiv_specialize]
  exact h t ht

/-- The form of `POLY.MvPolynomial.holdsOnSubprogressions_irreducible_specialize_one` for a field
with the weak Hilbert property for `r` parameters. -/
private theorem WeakHilbertProperty.holdsOnSubprogressions_irreducible_specialize_one
    (hW : WeakHilbertProperty K r)
    {F : MvPolynomial (Fin r ⊕ Fin 1) K} (hF : Irreducible F)
    (hFx : F ∉ Set.range (rename (Sum.inl : Fin r → Fin r ⊕ Fin 1))) :
    HoldsOnSubprogressions fun t : Fin r → ℤ ↦
      Irreducible (specialize (fun i ↦ (t i : K)) F) :=
  holdsOnSubprogressions_irreducible_specialize_of_holdsOnProgression
    (fun _ hG hGx ↦ hW.holdsOnProgression_irreducible_specialize_one hG hGx) hF hFx



/-- The form of `POLY.MvPolynomial.holdsOnSubprogressions_eval_ne_zero` for a field with the weak
Hilbert property for `r` parameters. -/
theorem _root_.solution
    (hW : WeakHilbertProperty K r) {F₀ : MvPolynomial (Fin r) K} (hF₀ : F₀ ≠ 0) :
    HoldsOnSubprogressions fun t : Fin r → ℤ ↦ eval (fun i ↦ (t i : K)) F₀ ≠ 0 := by
  set G : MvPolynomial (Fin r ⊕ Fin 1) K := rename Sum.inl F₀ * X (Sum.inr 0) + 1
  have hG : sumUniqueAlgEquiv (Fin r) (Fin 1) K G =
      Polynomial.C F₀ * Polynomial.X + Polynomial.C 1 := by
    simp [G]
  have hirr : Irreducible G := by
    rw [← MulEquiv.irreducible_iff (sumUniqueAlgEquiv (Fin r) (Fin 1) K), hG]
    exact Polynomial.irreducible_of_degree_eq_one_of_isRelPrime_coeff
      (Polynomial.degree_linear hF₀) (by simpa using isRelPrime_one_left)
  have hx : G ∉ Set.range (rename Sum.inl) := by
    rintro ⟨p, hp⟩
    have := congrArg (fun q ↦ (sumUniqueAlgEquiv (Fin r) (Fin 1) K q).coeff 1) hp
    simp only [hG, sumUniqueAlgEquiv_rename_inl, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C, ite_true, one_ne_zero, ite_false, add_zero] at this
    exact hF₀ this.symm
  refine (hW.holdsOnSubprogressions_irreducible_specialize_one hirr hx).mono fun t ht h0 ↦ ?_
  simp [G, h0] at ht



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
