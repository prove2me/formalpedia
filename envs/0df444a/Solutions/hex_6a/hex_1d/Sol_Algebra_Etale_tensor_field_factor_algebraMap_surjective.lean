-- Prove2me | solution 1 for Algebra.Etale.tensor_field_factor_algebraMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:09:56.2917+00:00
-- url     : https://prove2.me/submissions/1042889d-5522-48e6-a048-34b1d471407e

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `Algebra.Etale.tensor_field_factor_algebraMap_surjective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open scoped TensorProduct

universe u v w z

open Polynomial

namespace Algebra.Etale

/-- Field quotients of $L\otimes_KE$ are $L$ when the minimal polynomial splits -/
theorem _root_.solution
    {K : Type u} {E : Type v} {L : Type w} {T : Type z}
    [hFieldK : Field K] [hFieldE : Field E]
    [hFieldL : Field L] [hFieldT : Field T]
    [hAlgebraKE : Algebra K E] [hAlgebraKL : Algebra K L]
    [hAlgebraLT : Algebra L T] [hAlgebraKT : Algebra K T]
    [hTower : IsScalarTower K L T]
    (pb : PowerBasis K E)
    (hSplit : ((minpoly K pb.gen).map (algebraMap K L)).Splits)
    (q : L ⊗[K] E →ₐ[L] T) (hq : Function.Surjective q) :
    Function.Surjective (algebraMap L T) := by
  let e : E →ₐ[K] T :=
    (q.restrictScalars K).comp
      (Algebra.TensorProduct.includeRight (R := K) (A := L) (B := E))
  have hzero : aeval (e pb.gen) (minpoly K pb.gen) = 0 := by
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have hroot :
      (((minpoly K pb.gen).map (algebraMap K L)).map
        (algebraMap L T)).IsRoot (e pb.gen) := by
    change Polynomial.eval (e pb.gen)
      (((minpoly K pb.gen).map (algebraMap K L)).map (algebraMap L T)) = 0
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq K L T,
      Polynomial.eval_map]
    exact hzero
  obtain ⟨r, hr⟩ := hSplit.mem_range_of_isRoot
    ((minpoly.monic pb.isIntegral_gen).map (algebraMap K L)).ne_zero hroot
  have hE : ∀ y : E, e y ∈ (algebraMap L T).range := by
    intro y
    obtain ⟨f, hf⟩ := pb.exists_eq_aeval' y
    refine ⟨f.eval₂ (algebraMap K L) r, ?_⟩
    calc
      algebraMap L T (f.eval₂ (algebraMap K L) r) =
          f.eval₂ (algebraMap K T) (e pb.gen) := by
        rw [Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq K L T, hr]
      _ = e (aeval pb.gen f) := Polynomial.aeval_algHom_apply e pb.gen f
      _ = e y := congrArg e hf.symm
  have hclosure :
      Subring.closure
        (Set.range (Algebra.TensorProduct.includeLeft : L →ₐ[K] L ⊗[K] E) ∪
          Set.range (Algebra.TensorProduct.includeRight : E →ₐ[K] L ⊗[K] E)) ≤
        (algebraMap L T).range.comap q.toRingHom := by
    refine Subring.closure_le.mpr ?_
    rintro x (⟨l, rfl⟩ | ⟨y, rfl⟩)
    · change q (Algebra.TensorProduct.includeLeft l) ∈ (algebraMap L T).range
      exact ⟨l, (q.commutes l).symm⟩
    · change e y ∈ (algebraMap L T).range
      exact hE y
  rw [Algebra.TensorProduct.closure_range_union_range_eq_top K L E] at hclosure
  intro t
  obtain ⟨x, hx⟩ := hq t
  have hmem : q x ∈ (algebraMap L T).range :=
    hclosure (show x ∈ (⊤ : Subring (L ⊗[K] E)) from trivial)
  rw [hx] at hmem
  exact hmem

end Algebra.Etale

end
