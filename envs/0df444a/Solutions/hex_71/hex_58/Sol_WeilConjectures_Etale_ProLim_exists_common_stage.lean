-- Prove2me | solution 1 for WeilConjectures.Etale.ProLim.exists_common_stage
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:12:12.398065+00:00
-- url     : https://prove2.me/submissions/c02c7588-0ec5-4535-954c-860f625b2ca4

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ProLim.exists_common_stage`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {Y : Scheme.{u}}
  {I : Type u}
  [SmallCategory I]
  [IsCofiltered I]
  {E : I ⥤ Y.Etale}

/-- In a cofiltered category, finitely many arrows into an object and an object over it factor through a common stage -/
theorem _root_.solution {ι : Type*} [Finite ι] {i : I} (k : ι → I) (a : ∀ α, k α ⟶ i)
    (l : Over i) :
    ∃ (m : I) (b : m ⟶ l.left) (b' : ∀ α, m ⟶ k α), ∀ α, b' α ≫ a α = b ≫ l.hom := by
  classical
  have := Fintype.ofFinite ι
  let O : Finset I := insert i (insert l.left (Finset.univ.image k))
  have hi : i ∈ O := Finset.mem_insert_self _ _
  have hl : l.left ∈ O := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hk (α : ι) : k α ∈ O :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ α)))
  let H : Finset (Σ' (X Y : I) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) :=
    insert ⟨l.left, i, hl, hi, l.hom⟩ (Finset.univ.image fun α ↦ ⟨k α, i, hk α, hi, a α⟩)
  obtain ⟨m, T, hT⟩ := IsCofiltered.inf_exists O H
  refine ⟨m, T hl, fun α ↦ T (hk α), fun α ↦ ?_⟩
  rw [hT (hk α) hi (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ α))),
    hT hl hi (Finset.mem_insert_self _ _)]

section Family

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left]
  [∀ i, QuasiSeparatedSpace (E.obj i).left]
  {ι : Type*}
  [Finite ι]
  {i : I}
  {V : (E.obj i).left.Etale}
  [CompactSpace V.left]
  [QuasiSeparatedSpace V.left]
  {k : ι → I}
  {a : ∀ α, k α ⟶ i}
  {V' : ∀ α, (E.obj (k α)).left.Etale}

end Family

end WeilConjectures.Etale.ProLim
end

end
