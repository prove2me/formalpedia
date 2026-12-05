-- Prove2me | solution 1 for WeilConjectures.Etale.exists_glue_ofArrows
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:16:03.582837+00:00
-- url     : https://prove2.me/submissions/ecd14117-a29c-47b2-82c2-d9822142be2d

import Mathlib
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_76.hex_31.Def_WeilConjectures_Etale_SheafLocalCriteria

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_glue_ofArrows`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X)

section Cover

variable {f s} [IsFinite f]

/-- Gluing sections over a finite disjoint open cover -/
theorem _root_.solution (G : SmallEtaleAbelianSheaf Y) {U : Y.Etale} {ι : Type*}
    {P : ι → Y.Etale} (e : ∀ i, P i ⟶ U) (hcov : ⋃ i, Set.range (e i).left = Set.univ)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Set.range (e i).left) (Set.range (e j).left))
    (hmono : ∀ i, Mono (e i).left) (τ : ∀ i, ToType (G.obj.obj (op (P i)))) :
    ∃ σ : ToType (G.obj.obj (op U)), ∀ i, G.obj.map (e i).op σ = τ i := by
  have hcovS : Sieve.ofArrows P e ∈ smallEtaleSiteTopology Y U :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff e).2 hcov
  have hG := (isSheaf_forget_ab G) _ hcovS
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate] at hG
  have hcomp : Presieve.Arrows.Compatible (G.obj ⋙ forget AddCommGrpCat) e τ := by
    intro i j Z gi gj hij
    by_cases h : i = j
    · subst h
      have : gi = gj := by
        apply MorphismProperty.Over.Hom.ext
        have h1 : gi.left ≫ (e i).left = gj.left ≫ (e i).left :=
          congrArg (fun k ↦ k.left) hij
        exact (cancel_mono (e i).left).1 h1
      rw [this]
    · have : IsEmpty Z.left := by
        refine ⟨fun z ↦ ?_⟩
        have h1 : gi.left ≫ (e i).left = gj.left ≫ (e j).left :=
          congrArg (fun k ↦ k.left) hij
        have h2 : (e i).left (gi.left z) = (e j).left (gj.left z) := by
          rw [← Scheme.Hom.comp_apply, h1, Scheme.Hom.comp_apply]
        exact Set.disjoint_left.1 (hdisj i j h) ⟨_, rfl⟩ ⟨_, h2.symm⟩
      have hz := isZero_obj_of_isEmpty G Z
      have : Subsingleton (ToType (G.obj.obj (op Z))) :=
        (AddCommGrpCat.isZero_iff_subsingleton).1 hz
      exact Subsingleton.elim _ _
  obtain ⟨σ, hσ, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 hG τ hcomp
  exact ⟨σ, hσ⟩

end Cover

variable {f s}

variable [IsFinite f] [IsAlgClosed Ω]

end WeilConjectures.Etale
end

end
