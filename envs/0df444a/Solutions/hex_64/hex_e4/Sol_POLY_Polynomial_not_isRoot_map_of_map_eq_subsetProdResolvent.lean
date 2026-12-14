-- Prove2me | solution 1 for POLY.Polynomial.not_isRoot_map_of_map_eq_subsetProdResolvent
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:06:50.644875+00:00
-- url     : https://prove2.me/submissions/b9d1b07e-6175-4aad-be85-607afdc0dbf3

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Definitions.hex_40.hex_37.Def_FourCubesMinimum_POLY_Irreducibility_HilbertResolvent

set_option autoImplicit false


section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
Adapted for the Prove2Me environment on Lean 4.33.1.
-/



/-!
# The resolvent reduction for Hilbert's irreducibility theorem

Let `A` be an integrally closed domain of characteristic zero with fraction field `K`, and let
`F ∈ A[x]` be monic and irreducible over `K`, of degree `n`, with roots `α₁, …, α_n` in a
splitting field `E`. For an integer `c`, the **subset-product resolvent**
`R(y) = ∏_S (y - ∏_{i ∈ S} (c - α_i))`, the product over the proper nonempty sub-multisets `S`
of the roots, has coefficients in `A`. For a suitable `c` the values `∏_{i ∈ S} (c - α_i)` are
pairwise distinct, and then `R` has no root in `K`: a root would be fixed by the Galois group,
so the factor `∏_{i ∈ S} (x - α_i)` of `F` would have coefficients in `K`. Conversely, if a
specialization `F_φ` of `F` under a ring homomorphism `φ : A →+* L` to a field factors with a
monic factor `G` of degree `d`, `0 < d < n`, then `G(c)` is a root of the specialization `R_φ`:
extending `φ` to the integral closure of `A` in `E` identifies the roots of `F_φ` with the
images of the `α_i`. Hence the irreducibility of `F_φ` follows from `R_φ` having no root in `L`.
This reduces Hilbert's irreducibility theorem to its statement for the absence of roots.

## Main definitions

* `POLY.Polynomial.subsetProdResolvent c n M`: the polynomial
  `∏_{0 < d < n} ∏_{S ≤ M, |S| = d} (y - ∏_{a ∈ S} (c - a))`.

## Main results

* `POLY.Polynomial.exists_ringHom_comp_algebraMap_eq`: a homomorphism from a domain to a field
  extends to an integral extension domain, with values in an algebraic closure.
* `POLY.Polynomial.irreducible_integralNormalization_iff`: over a field the integral
  normalization of a nonzero polynomial is irreducible exactly when the polynomial is.
* `POLY.Polynomial.separable_subsetProdResolvent`: the resolvent is separable when the products
  are pairwise distinct.
* `POLY.Polynomial.exists_monic_separable_resolvent` and `POLY.Polynomial.exists_monic_resolvent`:
  the resolvent reduction.

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Section 1.9, Lemma 2, p. 77 (the reduction of irreducibility to the absence of zeros,
  there via Theorem 15; used in the proof of Theorem 46, p. 300).
-/


open Polynomial

namespace POLY.Polynomial

universe u v

variable {T U : Type*} [CommRing T] [CommRing U]







/-- Over a domain, the roots of the subset-product resolvent are the products
`∏_{a ∈ S} (c - a)` over sub-multisets `S` with `0 < |S| < n`. -/
private theorem isRoot_subsetProdResolvent_iff [IsDomain T] {c z : T} {n : ℕ} {M : Multiset T} :
    (subsetProdResolvent c n M).IsRoot z ↔
      ∃ d ∈ Finset.Ioo 0 n, ∃ S ∈ M.powersetCard d, z = (S.map (c - ·)).prod := by
  simp [subsetProdResolvent, IsRoot, eval_prod, eval_multiset_prod, Finset.prod_eq_zero_iff,
    Multiset.prod_eq_zero_iff, sub_eq_zero]







section Galois

variable {A K E : Type*} [CommRing A] [Field K] [Field E] [Algebra A K] [Algebra K E]
  [Algebra A E] [IsScalarTower A K E] [IsGalois K E] [FiniteDimensional K E]

/-- A polynomial over a finite Galois extension `E/K` fixed by the Galois group has its
coefficients in `K`. -/
private theorem mem_lifts_of_forall_map_eq {p : E[X]} (hp : ∀ σ : Gal(E/K), p.map (σ : E →+* E) = p) :
    p ∈ lifts (algebraMap K E) := by
  refine (lifts_iff_coeff_lifts p).2 fun i ↦ ?_
  refine (IsGalois.mem_range_algebraMap_iff_fixed _).2 fun σ ↦ ?_
  simpa using congrArg (·.coeff i) (hp σ)

omit [IsGalois K E] [FiniteDimensional K E] in
/-- The Galois group permutes the roots of a polynomial with coefficients in `A` that splits in
`E`. -/
private theorem map_roots_map_algebraMap_eq {F : A[X]} (hsplit : (F.map (algebraMap A E)).Splits)
    (σ : Gal(E/K)) :
    (F.map (algebraMap A E)).roots.map σ = (F.map (algebraMap A E)).roots := by
  have : (F.map (algebraMap A E)).map (σ : E →+* E) = F.map (algebraMap A E) := by
    rw [map_map]
    congr 1
    ext a
    simp [IsScalarTower.algebraMap_apply A K E]
  have h := hsplit.roots_map_of_injective (σ : E →+* E).injective
  rw [this] at h
  exact h.symm

/-- If `F` is monic, irreducible over `K` and split in the Galois extension `E`, and the products
`∏_{a ∈ S} (c - a)` over sub-multisets of its roots are pairwise distinct, then a polynomial `R`
over `A` mapping to the subset-product resolvent of the roots has no root in `K`. -/
theorem _root_.solution {F : A[X]} (hF : F.Monic)
    (hirr : Irreducible (F.map (algebraMap A K))) (hsplit : (F.map (algebraMap A E)).Splits)
    {c : ℕ} (hc : ∀ S ∈ (F.map (algebraMap A E)).roots.powerset,
      ∀ S' ∈ (F.map (algebraMap A E)).roots.powerset,
        (S.map ((c : E) - ·)).prod = (S'.map ((c : E) - ·)).prod → S = S')
    {R : A[X]} (hR : R.map (algebraMap A E) =
      subsetProdResolvent (c : E) F.natDegree (F.map (algebraMap A E)).roots) (z : K) :
    ¬ (R.map (algebraMap A K)).IsRoot z := by
  set M := (F.map (algebraMap A E)).roots
  intro hz
  have hzE : (subsetProdResolvent (c : E) F.natDegree M).IsRoot (algebraMap K E z) := by
    have : R.map (algebraMap A E) = (R.map (algebraMap A K)).map (algebraMap K E) := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    rw [← hR, this]
    exact (isRoot_map_iff (algebraMap K E).injective).2 hz
  obtain ⟨d, hd, S, hS, hzS⟩ := isRoot_subsetProdResolvent_iff.1 hzE
  obtain ⟨hSM, hSd⟩ := Multiset.mem_powersetCard.1 hS
  have hfix : ∀ σ : Gal(E/K), S.map σ = S := fun σ ↦ by
    refine hc _ (Multiset.mem_powerset.2 ?_) S (Multiset.mem_powerset.2 hSM) ?_
    · exact (Multiset.map_le_map hSM).trans_eq (map_roots_map_algebraMap_eq hsplit σ)
    · have := congrArg σ hzS
      rw [AlgEquiv.commutes, map_multiset_prod, Multiset.map_map] at this
      rw [← hzS, this, Multiset.map_map]
      simp
  set G := (S.map fun a ↦ X - C a).prod with hG
  have hGm : G.Monic := monic_multiset_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
  obtain ⟨g, hgG, hgdeg, hgm⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_forall_map_eq fun σ ↦ calc
      G.map (σ : E →+* E) = ((S.map σ).map fun a ↦ X - C a).prod := by
        simp [hG, Polynomial.map_multiset_prod, Multiset.map_map]
      _ = G := by rw [hfix σ]) hGm
  have hdvd : g ∣ F.map (algebraMap A K) := by
    rw [← map_dvd_map' (algebraMap K E), hgG, map_map, ← IsScalarTower.algebraMap_eq,
      hsplit.eq_prod_roots_of_monic (hF.map _)]
    exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hSM)
  have hgd : g.natDegree = d := by
    rw [hgdeg, natDegree_multiset_prod_X_sub_C_eq_card, hSd]
  rcases hirr.dvd_iff.1 hdvd with hu | ha
  · have := natDegree_eq_zero_of_isUnit hu
    exact (Finset.mem_Ioo.1 hd).1.ne' (hgd ▸ this)
  · have := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated ha)
    rw [hF.natDegree_map, hgd] at this
    exact (Finset.mem_Ioo.1 hd).2.ne' this

end Galois



section Integral

variable {A E : Type*} [CommRing A] [Field E] [Algebra A E]







end Integral











end POLY.Polynomial

end
