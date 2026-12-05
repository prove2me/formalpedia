-- Prove2me | solution 1 for Algebra.Etale.exists_finite_separable_splitting_extension
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:48:33.570387+00:00
-- url     : https://prove2.me/submissions/2f68902a-31ea-4ca8-bc91-71971be1b034

import Mathlib
import Theorems.hex_9f.hex_81.Thm_Algebra_Etale_etale_field_product_separable_extensions
import Theorems.hex_c3.hex_9d.Thm_Algebra_Etale_tensor_product_split_of_minpoly_splits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Algebra.Etale.exists_finite_separable_splitting_extension`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open scoped TensorProduct

universe u v w z

open Polynomial

namespace Algebra.Etale

private def uncurry_algEquiv
    {I : Type u} (J : I → Type v) (L : Type w)
    [hFieldL : Field L] :
    (∀ i, J i → L) ≃ₐ[L] ((Σ i, J i) → L) where
  toFun f ij := f ij.1 ij.2
  invFun f i j := f ⟨i, j⟩
  left_inv f := by
    funext i j
    rfl
  right_inv f := by
    funext ij
    rfl
  map_mul' f g := rfl
  map_add' f g := rfl
  commutes' l := rfl

end Algebra.Etale

set_option maxHeartbeats 400000 in

/-- Étale algebras over a field split over a finite separable extension -/
theorem _root_.solution
    (K : Type u) (A : Type v)
    [hFieldK : Field K] [hRingA : CommRing A] [hAlgebraKA : Algebra K A]
    [hEtaleKA : Algebra.Etale K A] :
    ∃ L : IntermediateField K (SeparableClosure K),
      Module.Finite K L ∧ Algebra.IsSeparable K L ∧
      Nonempty ((L ⊗[K] A) ≃ₐ[L] (Fin (Module.finrank K A) → L)) := by
  classical
  obtain ⟨I, hFiniteI, E, hFieldE, hAlgebraKE, eA, hE⟩ :=
    (Algebra.Etale.etale_field_product_separable_extensions K A).mp hEtaleKA
  letI hIndexFinite : Finite I := hFiniteI
  letI hIndexFintype : Fintype I := Fintype.ofFinite I
  letI hFields : ∀ i, Field (E i) := hFieldE
  letI hAlgebras : ∀ i, Algebra K (E i) := hAlgebraKE
  letI hModulesFinite : ∀ i, Module.Finite K (E i) := fun i => (hE i).1
  letI hSeparable : ∀ i, Algebra.IsSeparable K (E i) := fun i => (hE i).2
  let pb (i : I) : PowerBasis K (E i) := Field.powerBasisOfFiniteOfSeparable K (E i)
  let p (i : I) : K[X] := minpoly K (pb i).gen
  let Omega := SeparableClosure K
  let roots : Set Omega := ⋃ i : I, (p i).rootSet Omega
  have hroots : roots.Finite :=
    Set.finite_iUnion (fun i => Polynomial.rootSet_finite (p i) Omega)
  letI hRootsFinite : Finite roots := hroots.to_subtype
  let lg := FiniteGaloisIntermediateField.adjoin K roots
  let L : IntermediateField K Omega := lg.toIntermediateField
  letI hFiniteL : Module.Finite K L :=
    (inferInstance : Module.Finite K lg)
  letI hSeparableL : Algebra.IsSeparable K L :=
    (inferInstance : Algebra.IsSeparable K lg)
  have hSplit : ∀ i : I, ((p i).map (algebraMap K L)).Splits := by
    intro i
    have hsep : (p i).Separable := Algebra.IsSeparable.isSeparable K (pb i).gen
    apply IntermediateField.splits_of_splits
      (IsSepClosed.splits_codomain (p i) hsep)
    intro x hx
    exact FiniteGaloisIntermediateField.subset_adjoin K roots
      (Set.mem_iUnion_of_mem i hx)
  have hlocal : ∀ i : I,
      ∃ (J : Type (max u v)) (hFiniteJ : Finite J),
        Nonempty ((L ⊗[K] E i) ≃ₐ[L] (J → L)) := by
    intro i
    exact Algebra.Etale.tensor_product_split_of_minpoly_splits (pb i) (hSplit i)
  choose J hJ eJ using hlocal
  letI hLocalFinite : ∀ i, Finite (J i) := hJ
  let es (i : I) : (L ⊗[K] E i) ≃ₐ[L] (J i → L) := Classical.choice (eJ i)
  let eProducts : (L ⊗[K] A) ≃ₐ[L] (∀ i, J i → L) :=
    ((Algebra.TensorProduct.congr (AlgEquiv.refl : L ≃ₐ[L] L) eA).trans
      (Algebra.TensorProduct.piRight K L L E)).trans (AlgEquiv.piCongrRight es)
  let eSum : (L ⊗[K] A) ≃ₐ[L] ((Σ i, J i) → L) :=
    eProducts.trans (Algebra.Etale.uncurry_algEquiv J L)
  letI hSumFintype : Fintype (Σ i, J i) := Fintype.ofFinite (Σ i, J i)
  let eFin : (L ⊗[K] A) ≃ₐ[L] (Fin (Fintype.card (Σ i, J i)) → L) :=
    eSum.trans (AlgEquiv.piCongrLeft' L (fun _ : Σ i, J i => L)
      (Fintype.equivFin (Σ i, J i)))
  have hcard : Fintype.card (Σ i, J i) = Module.finrank K A := by
    calc
      Fintype.card (Σ i, J i) = Module.finrank L ((Σ i, J i) → L) :=
        (Module.finrank_pi L).symm
      _ = Module.finrank L (L ⊗[K] A) := eSum.toLinearEquiv.finrank_eq.symm
      _ = Module.finrank K A := Module.finrank_baseChange
  refine ⟨L, hFiniteL, hSeparableL, ?_⟩
  rw [← hcard]
  exact ⟨eFin⟩

end
