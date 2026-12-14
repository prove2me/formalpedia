-- Prove2me | solution 1 for POLY.MvPolynomial.holdsOnSubprogressions_irreducible_map
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:39:52.282355+00:00
-- url     : https://prove2.me/submissions/6e3b3471-f336-43f0-a6d3-d28f3817592f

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
import Theorems.hex_00.hex_7f.Thm_Finsupp_exists_injOn_weight
import Theorems.hex_4c.hex_d5.Thm_POLY_MvPolynomial_irreducible_map_of_kronecker
import Theorems.hex_5d.hex_1b.Thm_POLY_MvPolynomial_totalDegree_eq_zero_or_exists_coeff_mul_sub_ne_zero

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

/-- The true property holds on every progression. -/
private theorem holdsOnSubprogressions_true : HoldsOnSubprogressions fun _ : Fin r → ℤ ↦ True :=
  fun a ha b ↦ ⟨a, ha, dvd_rfl, b, fun _ ↦ rfl, fun _ _ ↦ trivial⟩

/-- Finitely many properties holding on subprogressions of every progression hold together on
subprogressions of every progression. -/
private theorem holdsOnSubprogressions_forall_mem {J : Type*} (S : Finset J)
    {P : J → (Fin r → ℤ) → Prop} (hP : ∀ j ∈ S, HoldsOnSubprogressions (P j)) :
    HoldsOnSubprogressions fun t ↦ ∀ j ∈ S, P j t := by
  classical
  induction S using Finset.induction_on with
  | empty => exact holdsOnSubprogressions_true.mono fun _ _ j hj ↦ absurd hj (by simp)
  | insert j S hj ih =>
    refine ((hP j (by simp)).and (ih fun k hk ↦ hP k (by simp [hk]))).mono ?_
    rintro t ⟨h₁, h₂⟩ k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    exacts [h₁, h₂ k hk]



end Progression

end POLY

end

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



end Kronecker

section Proportional

variable {R : Type*} [CommRing R] [IsDomain R] {s : ℕ}



variable [UniqueFactorizationMonoid R]



end Proportional

section Reduction

variable {R K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field K]
  {s : ℕ}







/-- **Kronecker's reduction** of Hilbert's irreducibility theorem from several variables to one.
Let `φ t : R →+* K` be ring homomorphisms indexed by `t ∈ ℤ^r`. Suppose that every nonzero
`c ∈ R` has `φ t c ≠ 0` on subprogressions of every progression, and that every irreducible
`g ∈ R[X]` of positive degree has irreducible image under `φ t` on subprogressions of every
progression. Then the same holds for every irreducible `F ∈ R[x₁, …, x_s]` of positive total
degree. -/
theorem _root_.solution {r : ℕ} (φ : (Fin r → ℤ) → R →+* K)
    (h₀ : ∀ c : R, c ≠ 0 → HoldsOnSubprogressions fun t ↦ φ t c ≠ 0)
    (h₁ : ∀ g : Polynomial R, Irreducible g → 0 < g.natDegree →
      HoldsOnSubprogressions fun t ↦ Irreducible (g.map (φ t)))
    {F : MvPolynomial (Fin s) R} (hF : Irreducible F) (hF0 : 0 < F.totalDegree) :
    HoldsOnSubprogressions fun t ↦ Irreducible (map (φ t) F) := by
  classical
  set T : Finset (Fin s →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ ↦ F.totalDegree)
  obtain ⟨e, he⟩ := Finsupp.exists_injOn_weight T
  have hT : ∀ d : Fin s →₀ ℕ, (d.sum fun _ n ↦ n) ≤ F.totalDegree → d ∈ T := fun d hd ↦ by
    rw [Finset.mem_Iic]
    intro k
    exact (Finsupp.le_degree k d).trans hd
  have hG0 : kronecker e F ≠ 0 := fun h ↦ hF.ne_zero (by
    rw [← kroneckerInv_kronecker he (support_subset_of_totalDegree_le hT le_rfl), h]
    simp [kroneckerInv])
  set M := kroneckerFactors e F
  have c₂ : HoldsOnSubprogressions fun t ↦ ∀ g ∈ M.toFinset, Irreducible (g.map (φ t)) :=
    holdsOnSubprogressions_forall_mem _ fun g hg ↦ by
      obtain ⟨hgG, hg0⟩ := Multiset.mem_filter.1 (Multiset.mem_toFinset.1 hg)
      exact h₁ g (UniqueFactorizationMonoid.irreducible_of_factor g hgG) hg0
  have c₃ : HoldsOnSubprogressions fun t ↦ ∀ I ∈ M.powerset.toFinset,
      ((kroneckerInv T e I.prod).totalDegree = 0 ∨
        (kroneckerInv T e (M - I).prod).totalDegree = 0) ∨
      ∀ κ : K, map (φ t) F ≠ C κ * map (φ t)
        (kroneckerInv T e I.prod * kroneckerInv T e (M - I).prod) :=
    holdsOnSubprogressions_forall_mem _ fun I _ ↦ by
      rcases totalDegree_eq_zero_or_exists_coeff_mul_sub_ne_zero hF hF0
        (kroneckerInv T e I.prod) (kroneckerInv T e (M - I).prod) with h | ⟨α, β, h⟩
      · exact holdsOnSubprogressions_true.mono fun _ _ ↦ Or.inl h
      · refine (h₀ _ h).mono fun t ht ↦ Or.inr fun κ hκ ↦ ht ?_
        have hc : ∀ γ, φ t (F.coeff γ) = κ * φ t ((kroneckerInv T e I.prod *
            kroneckerInv T e (M - I).prod).coeff γ) := fun γ ↦ by
          simpa only [coeff_map, coeff_C_mul] using
            congrArg (fun p : MvPolynomial (Fin s) K ↦ p.coeff γ) hκ
        rw [map_sub, map_mul, map_mul, hc α, hc β]
        ring
  refine ((h₀ _ (Polynomial.leadingCoeff_ne_zero.2 hG0)).and (c₂.and c₃)).mono
    fun t ⟨ht₁, ht₂, ht₃⟩ ↦ irreducible_map_of_kronecker (φ t) hF0 he hT ht₁
      (fun g hg ↦ ht₂ g (Multiset.mem_toFinset.2 hg))
      fun I hI ↦ ht₃ I (Multiset.mem_toFinset.2 (Multiset.mem_powerset.2 hI))

end Reduction

end MvPolynomial

end POLY

end
