-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.zG_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:55:11.208048+00:00
-- url     : https://prove2.me/submissions/132e6455-f4a7-41b0-9cd1-c54c66931993

import Mathlib
import Definitions.hex_d7.hex_66.Def_WeilConjectures_TraceFormula_FinitenessCoverGlue2Heavy1

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.zG_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X} {M₀ : Type u} [AddCommGroup M₀]
  [Finite M₀] (hL : LocFramed L M₀)

/-- The glued frame detects maps -/
theorem _root_.solution {W : X.Etale} (t₁ t₂ : W ⟶ PG hL) (h : frRes (zG hL) t₁ = frRes (zG hL) t₂) :
    t₁ = t₂ := by
  apply MorphismProperty.Over.Hom.ext
  refine Scheme.hom_ext_of_forall _ _ fun w ↦ ?_
  obtain ⟨V, hV⟩ := exists_affine_mem (W.hom w)
  let O := W.hom ⁻¹ᵁ V.1
  refine ⟨O, hV, ?_⟩
  obtain ⟨c₁, hc₁⟩ := exists_lift_jV hL V (openHom O ≫ t₁) fun y ↦ y.2
  obtain ⟨c₂, hc₂⟩ := exists_lift_jV hL V (openHom O ≫ t₂) fun y ↦ y.2
  have hπ : c₁ ≫ (RV hL V).π = c₂ ≫ (RV hL V).π := by
    apply MorphismProperty.Over.Hom.ext
    rw [← cancel_mono V.1.ι]
    have e : ∀ c : openObj O ⟶ (RV hL V).P, (c ≫ (RV hL V).π).left ≫ V.1.ι =
        (c ≫ jV hL V).left ≫ pG hL := fun c ↦ by
      change c.left ≫ (RV hL V).π.left ≫ V.1.ι = c.left ≫ ιG hL V ≫ pG hL
      rw [ιG_pG]
    rw [e, e, hc₁, hc₂]
    change (O.ι ≫ t₁.left) ≫ pG hL = (O.ι ≫ t₂.left) ≫ pG hL
    rw [Category.assoc, Category.assoc]
    erw [MorphismProperty.Over.w t₁, MorphismProperty.Over.w t₂]
  have hc : c₁ = c₂ := (RV hL V).inj _ _ hπ (by
    rw [← zG_jV, frRes_frRes, frRes_frRes, hc₁, hc₂, ← frRes_frRes, ← frRes_frRes, h])
  have := congrArg (fun k ↦ k.left) (hc₁.symm.trans (hc ▸ hc₂))
  exact this

end WeilConjectures.TraceFormula.Finiteness
end

end
