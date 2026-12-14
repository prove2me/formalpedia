-- Prove2me | solution 1 for POLY.MvPolynomial.irreducible_map_of_kronecker
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:20:09.308703+00:00
-- url     : https://prove2.me/submissions/e2be12ee-5404-4179-89e8-a1cf805e20ae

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
import Theorems.hex_b5.hex_6f.Thm_POLY_MvPolynomial_associated_map_kronecker_prod
import Theorems.hex_4e.hex_ff.Thm_POLY_exists_le_associated_of_mul_associated_prod

set_option autoImplicit false


section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
SPDX-License-Identifier: Apache-2.0
The substitution lemmas are from Tau Ceti. The separating weight below is
proved directly with positional notation for this finite-variable application.
-/



open scoped BigOperators

namespace Finsupp





end Finsupp

namespace MvPolynomial

open Finsupp

variable {R σ : Type*} [CommSemiring R]

private theorem aeval_X_pow_left_monomial (c : σ → ℕ) (m : σ →₀ ℕ) (r : R) :
    aeval (fun i ↦ (Polynomial.X : Polynomial R) ^ c i) (monomial m r) =
      Polynomial.monomial (weight c m) r := by
  rw [aeval_monomial, Polynomial.algebraMap_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
  congr 1
  simp only [Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum, weight_apply, Finsupp.sum,
    smul_eq_mul, mul_comm]

private theorem coeff_aeval_X_pow_weight {e : σ → ℕ} {T : Set (σ →₀ ℕ)} (he : Set.InjOn (weight e) T)
    {f : MvPolynomial σ R} (hf : ↑f.support ⊆ T) {μ : σ →₀ ℕ} (hμ : μ ∈ T) :
    (aeval (fun s ↦ (Polynomial.X : Polynomial R) ^ e s) f).coeff (weight e μ) = f.coeff μ := by
  classical
  conv_lhs => rw [f.as_sum]
  simp only [map_sum, aeval_X_pow_left_monomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single μ (fun ν hν hne ↦ ite_eq_right_iff.mpr fun h ↦
    absurd (he (hf hν) hμ h) hne) fun h ↦ by simp [notMem_support_iff.mp h]]
  simp

end MvPolynomial

end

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





/-- The Kronecker substitution commutes with maps of the coefficients. -/
private theorem kronecker_map (f : R →+* S) (e : σ → ℕ) (p : MvPolynomial σ R) :
    kronecker e (map f p) = (kronecker e p).map f := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [kronecker]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp_all [kronecker]

/-- `kroneckerInv` commutes with maps of the coefficients. -/
private theorem kroneckerInv_map (f : R →+* S) (T : Finset (σ →₀ ℕ)) (e : σ → ℕ) (q : Polynomial R) :
    kroneckerInv T e (q.map f) = map f (kroneckerInv T e q) := by
  simp [kroneckerInv, map_sum]

/-- `kroneckerInv` commutes with multiplication by constants. -/
private theorem kroneckerInv_C_mul (T : Finset (σ →₀ ℕ)) (e : σ → ℕ) (c : R) (q : Polynomial R) :
    kroneckerInv T e (Polynomial.C c * q) = C c * kroneckerInv T e q := by
  simp [kroneckerInv, Finset.mul_sum, C_mul_monomial]

/-- `kroneckerInv` inverts the Kronecker substitution on polynomials supported in `T`. -/
private theorem kroneckerInv_kronecker {T : Finset (σ →₀ ℕ)} {e : σ → ℕ}
    (he : Set.InjOn (weight e) (T : Set (σ →₀ ℕ))) {p : MvPolynomial σ R}
    (hp : p.support ⊆ T) : kroneckerInv T e (kronecker e p) = p := by
  classical
  ext μ
  simp only [kroneckerInv, coeff_sum, coeff_monomial, Finset.sum_ite_eq', kronecker]
  split_ifs with hμ
  · exact coeff_aeval_X_pow_weight he (by exact_mod_cast hp) hμ
  · exact (MvPolynomial.notMem_support_iff.1 fun h ↦ hμ (hp h)).symm

/-- Polynomials of total degree at most `D` are supported in a set `T` that contains every
exponent of degree at most `D`. -/
private theorem support_subset_of_totalDegree_le {T : Finset (σ →₀ ℕ)}
    {D : ℕ} (hT : ∀ d : σ →₀ ℕ, (d.sum fun _ n ↦ n) ≤ D → d ∈ T)
    {p : MvPolynomial σ R} (hp : p.totalDegree ≤ D) : p.support ⊆ T :=
  fun _ hd ↦ hT _ ((le_totalDegree hd).trans hp)

/-- Mapping the coefficients does not increase the total degree. -/
private theorem totalDegree_map_le (f : R →+* S)
    (p : MvPolynomial σ R) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

end Kronecker

section Proportional

variable {R : Type*} [CommRing R] [IsDomain R] {s : ℕ}



variable [UniqueFactorizationMonoid R]



end Proportional

section Reduction

variable {R K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field K]
  {s : ℕ}





omit [IsDomain R] in
/-- **Kronecker's reduction, pointwise.** Let `F` have positive total degree, `weight e`
injective on a set `T` of exponents containing those of degree at most that of `F`, and
`ψ : R →+* K`. Suppose that `ψ` keeps the leading coefficient of the Kronecker substitution
`G` of `F`, that the images of the irreducible factors of positive degree of `G` are
irreducible, and that for every subproduct `P` of these factors with complementary subproduct
`Q`, either `kroneckerInv P` or `kroneckerInv Q` is constant or the image of `F` is not a
multiple of the image of `kroneckerInv P * kroneckerInv Q`. Then the image of `F` is
irreducible. -/
theorem _root_.solution [DecidableEq R] (ψ : R →+* K) {F : MvPolynomial (Fin s) R}
    (hF0 : 0 < F.totalDegree) {T : Finset (Fin s →₀ ℕ)} {e : Fin s → ℕ}
    (he : Set.InjOn (weight e) (T : Set (Fin s →₀ ℕ)))
    (hT : ∀ d : Fin s →₀ ℕ, (d.sum fun _ n ↦ n) ≤ F.totalDegree → d ∈ T)
    (hlc : ψ (kronecker e F).leadingCoeff ≠ 0)
    (hirr : ∀ g ∈ kroneckerFactors e F, Irreducible (g.map ψ))
    (hprop : ∀ I ≤ kroneckerFactors e F,
      ((kroneckerInv T e I.prod).totalDegree = 0 ∨
        (kroneckerInv T e (kroneckerFactors e F - I).prod).totalDegree = 0) ∨
      ∀ κ : K, map ψ F ≠ C κ * map ψ
        (kroneckerInv T e I.prod * kroneckerInv T e (kroneckerFactors e F - I).prod)) :
    Irreducible (map ψ F) := by
  set M := kroneckerFactors e F
  have hassoc := associated_map_kronecker_prod ψ e hlc
  have hGt0 : (kronecker e F).map ψ ≠ 0 := fun h ↦ hlc (by
    rw [Polynomial.leadingCoeff, ← Polynomial.coeff_map, h, Polynomial.coeff_zero])
  rw [← kronecker_map] at hassoc hGt0
  have hFt0 : map ψ F ≠ 0 := fun h ↦ hGt0 (by rw [h, map_zero])
  have hFsupp : F.support ⊆ T := support_subset_of_totalDegree_le hT le_rfl
  refine irreducible_iff.2 ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨κ, -, hκ⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    have hdeg := Polynomial.natDegree_map_of_leadingCoeff_ne_zero ψ hlc
    rw [← kronecker_map, hκ] at hdeg
    have hCK : kronecker (σ := Fin s) e (C κ) = Polynomial.C κ := by simp [kronecker]
    have hCR : ∀ c : R, kronecker (σ := Fin s) e (C c) = Polynomial.C c := fun c ↦ by
      simp [kronecker]
    rw [hCK, Polynomial.natDegree_C] at hdeg
    have hG : kronecker e F = kronecker e (C ((kronecker e F).coeff 0)) := by
      rw [hCR]
      exact Polynomial.eq_C_of_natDegree_eq_zero hdeg.symm
    have := congrArg (kroneckerInv T e) hG
    rw [kroneckerInv_kronecker he hFsupp, kroneckerInv_kronecker he
      (support_subset_of_totalDegree_le hT (by simp))] at this
    rw [this, totalDegree_C] at hF0
    exact lt_irrefl 0 hF0
  · by_contra! hnu
    have ha0 : a ≠ 0 := fun h ↦ hFt0 (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h ↦ hFt0 (by rw [hab, h, mul_zero])
    have hdeg : a.totalDegree + b.totalDegree ≤ F.totalDegree := by
      rw [← totalDegree_mul_of_isDomain ha0 hb0, ← hab]
      exact totalDegree_map_le ψ F
    have hasupp : a.support ⊆ T := support_subset_of_totalDegree_le hT (by omega)
    have hbsupp : b.support ⊆ T := support_subset_of_totalDegree_le hT (by omega)
    rw [hab, map_mul] at hassoc
    obtain ⟨I, hI, hIa, hIb⟩ := exists_le_associated_of_mul_associated_prod (Polynomial.map ψ) M
      (fun g hg ↦ (hirr g hg).prime) hassoc
    rw [← Polynomial.map_multiset_prod] at hIa hIb
    obtain ⟨u, hu⟩ := hIa.symm
    obtain ⟨κ₁, -, hκ₁⟩ := Polynomial.isUnit_iff.1 u.isUnit
    obtain ⟨v, hv⟩ := hIb.symm
    obtain ⟨κ₂, -, hκ₂⟩ := Polynomial.isUnit_iff.1 v.isUnit
    have ha : a = C κ₁ * map ψ (kroneckerInv T e I.prod) := by
      rw [← kroneckerInv_kronecker he hasupp, ← hu, ← hκ₁, mul_comm, kroneckerInv_C_mul,
        kroneckerInv_map]
    have hb : b = C κ₂ * map ψ (kroneckerInv T e (M - I).prod) := by
      rw [← kroneckerInv_kronecker he hbsupp, ← hv, ← hκ₂, mul_comm, kroneckerInv_C_mul,
        kroneckerInv_map]
    rcases hprop I hI with (hA | hB) | hne
    · rw [totalDegree_eq_zero_iff_eq_C.1 hA, map_C, ← C_mul] at ha
      refine hnu.1 (ha ▸ (isUnit_iff_ne_zero.2 fun h ↦ ha0 ?_).map C)
      rw [ha, h, C_0]
    · rw [totalDegree_eq_zero_iff_eq_C.1 hB, map_C, ← C_mul] at hb
      refine hnu.2 (hb ▸ (isUnit_iff_ne_zero.2 fun h ↦ hb0 ?_).map C)
      rw [hb, h, C_0]
    · exact hne (κ₁ * κ₂) (by simp only [hab, ha, hb, map_mul]; ring)



end Reduction

end MvPolynomial

end POLY

end
