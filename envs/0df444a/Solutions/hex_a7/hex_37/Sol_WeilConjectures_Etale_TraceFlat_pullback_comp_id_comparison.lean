-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.pullback_comp_id_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:51:59.71416+00:00
-- url     : https://prove2.me/submissions/5790c426-ec5c-407a-b76d-5f667b332102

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
# Solution of `WeilConjectures.Etale.TraceFlat.pullback_comp_id_comparison`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale.TraceFlat

/-- Comparison of iterated pullbacks along an identity -/
theorem _root_.solution {X Y W : Scheme.{0}} (f : X ⟶ Y) (v : W ⟶ Y)
    (a : pullback v f ⟶ pullback v (𝟙 X ≫ f))
    (b : pullback v (𝟙 X ≫ f) ⟶ pullback (pullback.snd v f) (𝟙 X))
    (c : pullback v f ⟶ pullback (pullback.snd v f) (𝟙 X))
    (ha₁ : a ≫ pullback.fst v (𝟙 X ≫ f) = pullback.fst v f)
    (ha₂ : a ≫ pullback.snd v (𝟙 X ≫ f) = pullback.snd v f)
    (hb₁ : b ≫ pullback.fst (pullback.snd v f) (𝟙 X) ≫ pullback.fst v f =
      pullback.fst v (𝟙 X ≫ f))
    (hb₂ : b ≫ pullback.snd (pullback.snd v f) (𝟙 X) = pullback.snd v (𝟙 X ≫ f))
    (hc₁ : c ≫ pullback.fst (pullback.snd v f) (𝟙 X) = 𝟙 (pullback v f))
    (hc₂ : c ≫ pullback.snd (pullback.snd v f) (𝟙 X) = pullback.snd v f) :
    a ≫ b = c := by
  have h : (a ≫ b) ≫ pullback.snd (pullback.snd v f) (𝟙 X) = pullback.snd v f := by
    rw [Category.assoc, hb₂, ha₂]
  have hcond : pullback.fst (pullback.snd v f) (𝟙 X) ≫ pullback.snd v f =
      pullback.snd (pullback.snd v f) (𝟙 X) :=
    pullback.condition.trans (Category.comp_id _)
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · simp only [Category.assoc, hb₁, ha₁]
      rw [← Category.assoc c, hc₁, Category.id_comp]
    · simpa only [Category.assoc, hcond] using h.trans hc₂.symm
  · exact h.trans hc₂.symm

end WeilConjectures.Etale.TraceFlat
end

end
