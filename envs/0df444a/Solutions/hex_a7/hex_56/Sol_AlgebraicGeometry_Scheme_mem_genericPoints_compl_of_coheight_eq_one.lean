-- Prove2me | solution 1 for AlgebraicGeometry.Scheme.mem_genericPoints_compl_of_coheight_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:25.411403+00:00
-- url     : https://prove2.me/submissions/be09cba1-6d25-4620-8657-e051cb6fe774

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.Scheme.mem_genericPoints_compl_of_coheight_eq_one`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open AlgebraicGeometry TopologicalSpace Order CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme

/-- Points of coheight one outside an open are generic points of the complement -/
theorem _root_.solution
    {X : Scheme.{u}} [IrreducibleSpace X] (U : X.Opens) [Nonempty U] {x : X}
    (hx : Order.coheight x = 1) (hxU : x ∉ U) :
    (⟨x, hxU⟩ : ↥((U : Set X)ᶜ)) ∈ genericPoints ↥((U : Set X)ᶜ) := by
  have hInd : Topology.IsInducing (Subtype.val : ↥((U : Set X)ᶜ) → X) :=
    Topology.IsInducing.subtypeVal

  have hgU : genericPoint X ∈ U := by
    obtain ⟨⟨y, hy⟩⟩ := ‹Nonempty U›
    exact ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨y, trivial, hy⟩
  refine ⟨isIrreducible_singleton.closure, fun T hT hle => ?_⟩

  have hT' : IsIrreducible (Subtype.val '' T) := hT.image _ continuous_subtype_val.continuousOn
  have hη : IsGenericPoint hT'.genericPoint (closure (Subtype.val '' T)) :=
    hT'.isGenericPoint_genericPoint_closure
  have hpT : (⟨x, hxU⟩ : ↥((U : Set X)ᶜ)) ∈ T := hle (subset_closure (Set.mem_singleton _))
  have hηx : hT'.genericPoint ⤳ x := hη.specializes (subset_closure ⟨_, hpT, rfl⟩)
  have hTc : closure (Subtype.val '' T) ⊆ (U : Set X)ᶜ :=
    closure_minimal (by rintro _ ⟨q, -, rfl⟩; exact q.2) U.isOpen.isClosed_compl
  have hηU : hT'.genericPoint ∉ (U : Set X) := hTc hη.mem

  have hηeq : hT'.genericPoint = x := by
    by_contra hne
    have h1 : x < hT'.genericPoint :=
      lt_of_le_not_ge hηx (fun h => hne (hηx.antisymm h).eq)
    have h2 : hT'.genericPoint < genericPoint X := by
      refine lt_of_le_not_ge (genericPoint_specializes _) (fun h => hηU ?_)
      rw [← ((genericPoint_specializes _).antisymm h).eq]
      exact hgU
    have h3 := Order.coheight_add_one_le h1
    have h4 := Order.coheight_add_one_le h2
    rw [hx] at h3
    have h5 : (1 : ℕ∞) + 1 ≤ 1 :=
      (add_le_add (le_add_self.trans h4) le_rfl).trans h3
    norm_num at h5

  intro t ht
  have hcl : closure (Subtype.val '' T) = closure ({x} : Set X) := by
    rw [← hηeq]; exact hη.symm
  rw [hInd.closure_eq_preimage_closure_image, Set.image_singleton]
  change t.1 ∈ closure ({x} : Set X)
  rw [← hcl]
  exact subset_closure ⟨t, ht, rfl⟩

end AlgebraicGeometry.Scheme
end

end
