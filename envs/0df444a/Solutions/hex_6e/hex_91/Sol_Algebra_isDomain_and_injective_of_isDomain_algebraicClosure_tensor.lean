-- Prove2me | solution 1 for Algebra.isDomain_and_injective_of_isDomain_algebraicClosure_tensor
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:13.068593+00:00
-- url     : https://prove2.me/submissions/c598319c-c2cb-45ce-a5a6-c16207fabd09

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Algebra.isDomain_and_injective_of_isDomain_algebraicClosure_tensor`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open TensorProduct

/-- Geometric integrality of a flat algebra gives integrality -/
theorem _root_.solution
    {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [Algebra A B] [Module.Flat A B]
    (hdom : IsDomain (AlgebraicClosure (FractionRing A) ⊗[A] B)) :
    IsDomain B ∧ Function.Injective (algebraMap A B) := by
  have := hdom
  have hinjK : Function.Injective (algebraMap A (AlgebraicClosure (FractionRing A))) := by
    rw [IsScalarTower.algebraMap_eq A (FractionRing A) (AlgebraicClosure (FractionRing A))]
    exact (algebraMap (FractionRing A) _).injective.comp (IsFractionRing.injective A _)
  have hR : Function.Injective (Algebra.TensorProduct.includeRight :
      B →ₐ[A] AlgebraicClosure (FractionRing A) ⊗[A] B) :=
    Algebra.TensorProduct.includeRight_injective hinjK
  refine ⟨hR.isDomain _, ?_⟩
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  have hu : IsUnit (algebraMap A (AlgebraicClosure (FractionRing A)) a) :=
    IsUnit.mk0 _ ((map_ne_zero_iff _ hinjK).mpr ha0)
  have h1 : (Algebra.TensorProduct.includeLeft : AlgebraicClosure (FractionRing A) →ₐ[A]
      AlgebraicClosure (FractionRing A) ⊗[A] B) (algebraMap A _ a) = 0 := by
    rw [AlgHom.commutes, ← (Algebra.TensorProduct.includeRight : B →ₐ[A] _).commutes, ha, map_zero]
  exact (hu.map Algebra.TensorProduct.includeLeft).ne_zero h1

end
