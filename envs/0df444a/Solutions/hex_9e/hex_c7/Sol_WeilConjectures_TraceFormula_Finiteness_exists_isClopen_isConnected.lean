-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_isClopen_isConnected
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:43:07.404005+00:00
-- url     : https://prove2.me/submissions/155a6de1-6025-45d6-8a67-0e2fc5d0913c

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.PreservesLimits
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_isClopen_isConnected`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace

namespace WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

universe u

/-- A nonempty noetherian topological space has a connected clopen subset -/
theorem _root_.solution {α : Type*} [TopologicalSpace α] [NoetherianSpace α]
    [Nonempty α] : ∃ Z : Set α, IsClopen Z ∧ IsConnected Z := by
  let S : Set (Closeds α) := {Z | IsClopen (Z : Set α) ∧ (Z : Set α).Nonempty}
  have hS : S.Nonempty := ⟨⊤, isClopen_univ, Set.univ_nonempty⟩
  obtain ⟨Z, ⟨hZc, hZne⟩, hmin⟩ := (wellFounded_lt (α := Closeds α)).has_min S hS
  refine ⟨Z, hZc, hZne, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro A B hA hB hAB hdisj
  by_cases hZA : (Z : Set α) ⊆ A
  · exact Or.inl hZA
  right
  obtain ⟨x, hxZ, hxA⟩ := Set.not_subset.1 hZA
  have hxB : x ∈ B := (hAB hxZ).resolve_left hxA

  have hZB : (Z : Set α) ∩ B = (Z : Set α) \ A := by
    ext y
    constructor
    · rintro ⟨hyZ, hyB⟩
      refine ⟨hyZ, fun hyA ↦ ?_⟩
      exact (Set.eq_empty_iff_forall_notMem.1 hdisj) y ⟨hyZ, hyA, hyB⟩
    · rintro ⟨hyZ, hyA⟩
      exact ⟨hyZ, (hAB hyZ).resolve_left hyA⟩
  have hcl : IsClopen ((Z : Set α) ∩ B) := by
    refine ⟨?_, hZc.isOpen.inter hB⟩
    rw [hZB]
    exact hZc.isClosed.sdiff hA
  let Z' : Closeds α := ⟨(Z : Set α) ∩ B, hcl.isClosed⟩
  have hZ'S : Z' ∈ S := ⟨hcl, x, hxZ, hxB⟩
  have hle : Z' ≤ Z := fun y hy ↦ hy.1
  have heq : Z' = Z := by
    by_contra h
    exact hmin Z' hZ'S (lt_of_le_of_ne hle h)
  intro y hy
  have : y ∈ (Z' : Set α) := by rw [heq]; exact hy
  exact this.2

end WeilConjectures.TraceFormula.Finiteness
end

end
