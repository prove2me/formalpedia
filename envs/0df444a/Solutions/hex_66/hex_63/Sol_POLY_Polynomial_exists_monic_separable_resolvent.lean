-- Prove2me | solution 1 for POLY.Polynomial.exists_monic_separable_resolvent
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:40:07.435557+00:00
-- url     : https://prove2.me/submissions/91abcacd-334c-465f-ae5c-19cca404d20f

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Definitions.hex_40.hex_37.Def_FourCubesMinimum_POLY_Irreducibility_HilbertResolvent
import Theorems.hex_de.hex_a7.Thm_POLY_Polynomial_exists_monic_map_eq_subsetProdResolvent
import Theorems.hex_03.hex_3c.Thm_POLY_Polynomial_exists_natCast_injOn_prod_sub
import Theorems.hex_3e.hex_a0.Thm_POLY_Polynomial_irreducible_map_of_forall_not_isRoot
import Theorems.hex_64.hex_e4.Thm_POLY_Polynomial_not_isRoot_map_of_map_eq_subsetProdResolvent
import Theorems.hex_81.hex_d3.Thm_POLY_Polynomial_separable_subsetProdResolvent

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















section Galois

variable {A K E : Type*} [CommRing A] [Field K] [Field E] [Algebra A K] [Algebra K E]
  [Algebra A E] [IsScalarTower A K E] [IsGalois K E] [FiniteDimensional K E]







end Galois



section Integral

variable {A E : Type*} [CommRing A] [Field E] [Algebra A E]







end Integral





/-- **The resolvent reduction, with separability.** Let `A` be an integrally closed domain of
characteristic zero and `F ∈ A[x]` monic and irreducible over the fraction field of `A`. There is
a monic `R ∈ A[y]`, separable and without a root over the fraction field, such that, for every
ring homomorphism `φ` from `A` to a field `L`, the specialization of `F` under `φ` is irreducible
whenever the specialization of `R` has no root in `L`. Schinzel, Section 1.9, Lemma 2, p. 77, in
the form used on p. 300. -/
theorem _root_.solution {A : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CharZero A] {F : A[X]} (hF : F.Monic)
    (hirr : Irreducible (F.map (algebraMap A (FractionRing A)))) :
    ∃ R : A[X], R.Monic ∧ (R.map (algebraMap A (FractionRing A))).Separable ∧
      (∀ z : FractionRing A, ¬ (R.map (algebraMap A (FractionRing A))).IsRoot z) ∧
      ∀ (L : Type v) [Field L] (φ : A →+* L), (∀ z : L, ¬ (R.map φ).IsRoot z) →
        Irreducible (F.map φ) := by
  set K := FractionRing A
  set E := (F.map (algebraMap A K)).SplittingField
  have : IsGalois K E := IsGalois.of_separable_splitting_field hirr.separable
  have hsplit : (F.map (algebraMap A E)).Splits := by
    rw [IsScalarTower.algebraMap_eq A K E, ← Polynomial.map_map]
    exact SplittingField.splits _
  have hinj : Function.Injective (algebraMap A E) := by
    rw [IsScalarTower.algebraMap_eq A K E]
    exact (algebraMap K E).injective.comp (IsFractionRing.injective A K)
  have : CharZero E := charZero_of_injective_algebraMap hinj
  have hn : F.natDegree ≠ 0 := by
    rw [← hF.natDegree_map (algebraMap A K)]
    exact (natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hirr)).ne'
  obtain ⟨c, hc⟩ := exists_natCast_injOn_prod_sub (F.map (algebraMap A E)).roots
  obtain ⟨R, hRm, hR⟩ := exists_monic_map_eq_subsetProdResolvent (K := K) hF hsplit c
  have hsep : (R.map (algebraMap A K)).Separable := by
    rw [← separable_map (algebraMap K E), Polynomial.map_map, ← IsScalarTower.algebraMap_eq, hR]
    refine separable_subsetProdResolvent _ (nodup_roots ?_) hc
    rw [IsScalarTower.algebraMap_eq A K E, ← Polynomial.map_map]
    exact hirr.separable.map
  exact ⟨R, hRm, hsep, not_isRoot_map_of_map_eq_subsetProdResolvent hF hirr hsplit hc hR,
    fun L _ φ h ↦ irreducible_map_of_forall_not_isRoot hF hn hsplit hinj hR φ h⟩





end POLY.Polynomial

end
