-- Prove2me | solution 1 for POLY.Polynomial.separable_subsetProdResolvent
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T21:07:44.719252+00:00
-- url     : https://prove2.me/submissions/58d4afc5-13a8-42e6-85da-807976cb3e5c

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





/-- The subset-product resolvent is monic. -/
private theorem monic_subsetProdResolvent (c : T) (n : ℕ) (M : Multiset T) :
    (subsetProdResolvent c n M).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ monic_multiset_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _









section Galois

variable {A K E : Type*} [CommRing A] [Field K] [Field E] [Algebra A K] [Algebra K E]
  [Algebra A E] [IsScalarTower A K E] [IsGalois K E] [FiniteDimensional K E]







end Galois



section Integral

variable {A E : Type*} [CommRing A] [Field E] [Algebra A E]







end Integral



/-- If the roots `M` are distinct and the products `∏_{a ∈ S} (c - a)` over the sub-multisets
`S ≤ M` are pairwise distinct, then the subset-product resolvent is separable. -/
theorem _root_.solution {E : Type*} [Field E] {c : E} (n : ℕ) {M : Multiset E}
    (hM : M.Nodup) (hc : ∀ S ∈ M.powerset, ∀ S' ∈ M.powerset,
      (S.map (c - ·)).prod = (S'.map (c - ·)).prod → S = S') :
    (subsetProdResolvent c n M).Separable := by
  classical
  set W := (Finset.Ioo 0 n).val.bind fun d ↦ (M.powersetCard d).map fun S ↦ (S.map (c - ·)).prod
  have hW : subsetProdResolvent c n M = (W.map fun a ↦ X - C a).prod := by
    rw [subsetProdResolvent, Finset.prod_eq_multiset_prod, Multiset.map_bind,
      Multiset.prod_bind]
    simp only [Multiset.map_map, Function.comp_def]
  have hsplit : (subsetProdResolvent c n M).Splits := by
    rw [hW]
    exact Splits.multisetProd fun f hf ↦ by
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hf
      exact Splits.X_sub_C a
  rw [← nodup_roots_iff_of_splits (monic_subsetProdResolvent c n M).ne_zero hsplit, hW,
    roots_multiset_prod_X_sub_C]
  have hpow : ∀ {d S}, S ∈ M.powersetCard d → S ∈ M.powerset := fun hS ↦
    Multiset.mem_powerset.2 (Multiset.mem_powersetCard.1 hS).1
  refine Multiset.nodup_bind.2 ⟨fun d _ ↦ ?_, ?_⟩
  · exact (hM.powersetCard : (M.powersetCard d).Nodup).map_on fun S hS S' hS' h ↦
      hc S (hpow hS) S' (hpow hS') h
  · refine (Finset.Ioo 0 n).nodup.pairwise fun d _ d' _ hdd' ↦ Multiset.disjoint_left.2 ?_
    intro z hz hz'
    obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨S', hS', h⟩ := Multiset.mem_map.1 hz'
    have := hc S' (hpow hS') S (hpow hS) h
    rw [this] at hS'
    exact hdd' ((Multiset.mem_powersetCard.1 hS).2.symm.trans (Multiset.mem_powersetCard.1 hS').2)







end POLY.Polynomial

end
