-- Prove2me | solution 1 for WeilConjectures.Etale.leftAdjFreeIso_comp
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:09:38.657574+00:00
-- url     : https://prove2.me/submissions/636f6542-2fe1-421b-a99d-1281a0f4dfb6

import Mathlib
import Definitions.hex_64.hex_ea.Def_WeilConjectures_Etale_FreeIsoCoherence
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.leftAdjFreeIso_comp`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u

section Generic

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  {C' : Type (u + 1)} [Category.{u} C'] (J' : GrothendieckTopology C')
  [HasSheafify J Ab.{u + 1}] [HasSheafify J' Ab.{u + 1}] (Φ : C' ⥤ C) [Φ.IsContinuous J' J]

end Generic

section Comp

variable {C₁ : Type (u + 1)} [Category.{u} C₁] (J₁ : GrothendieckTopology C₁)
  {C₂ : Type (u + 1)} [Category.{u} C₂] (J₂ : GrothendieckTopology C₂)
  {C₃ : Type (u + 1)} [Category.{u} C₃] (J₃ : GrothendieckTopology C₃)
  [HasSheafify J₁ Ab.{u + 1}] [HasSheafify J₂ Ab.{u + 1}] [HasSheafify J₃ Ab.{u + 1}]
  (Φ₁ : C₂ ⥤ C₁) (Φ₂ : C₃ ⥤ C₂) (Φ : C₃ ⥤ C₁)
  [Φ₁.IsContinuous J₂ J₁] [Φ₂.IsContinuous J₃ J₂] [Φ.IsContinuous J₃ J₁]
  (ε : Φ₂ ⋙ Φ₁ ≅ Φ)
  {L₁ : Sheaf J₂ Ab.{u + 1} ⥤ Sheaf J₁ Ab.{u + 1}}
  (adj₁ : L₁ ⊣ Φ₁.sheafPushforwardContinuous Ab.{u + 1} J₂ J₁)
  {L₂ : Sheaf J₃ Ab.{u + 1} ⥤ Sheaf J₂ Ab.{u + 1}}
  (adj₂ : L₂ ⊣ Φ₂.sheafPushforwardContinuous Ab.{u + 1} J₃ J₂)
  {L : Sheaf J₃ Ab.{u + 1} ⥤ Sheaf J₁ Ab.{u + 1}}
  (adj : L ⊣ Φ.sheafPushforwardContinuous Ab.{u + 1} J₃ J₁)

/-- The free sheaf isomorphism of a left adjoint is compatible with composition -/
theorem _root_.solution (W : C₃) :
    (leftAdjFreeIso J₁ J₃ Φ adj W).hom =
      (compIso J₁ J₂ J₃ Φ₁ Φ₂ Φ ε adj₁ adj₂ adj).inv.app _ ≫
        L₁.map (leftAdjFreeIso J₂ J₃ Φ₂ adj₂ W).hom ≫
          (leftAdjFreeIso J₁ J₂ Φ₁ adj₁ (Φ₂.obj W)).hom ≫
            (freeSheafFunctor J₁).map (ε.hom.app W) := by
  apply (adj.homEquiv _ _).injective
  apply (homFreeSheafEquiv J₃ W _).injective
  rw [homEquiv_leftAdjFreeIso_hom', homFreeSheafEquiv_homFreePush,
    homEquiv_conj (adj₂.comp adj₁) adj, Adjunction.conjugateEquiv_leftAdjointCompIso_inv,
    Adjunction.comp_homEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_left,
    homEquiv_leftAdjFreeIso_hom, homEquiv_leftAdjFreeIso_hom, homFreeSheafEquiv_comp]
  have e1 : homFreeSheafEquiv J₃ W ((Φ₂.sheafPushforwardContinuous Ab.{u + 1} J₃ J₂).obj
      ((Φ₁.sheafPushforwardContinuous Ab.{u + 1} J₂ J₁).obj (freeSheaf J₁ (Φ.obj W))))
      (homFreePush J₂ J₃ Φ₂ W _ (homFreePush J₁ J₂ Φ₁ (Φ₂.obj W) _
        ((freeSheafFunctor J₁).map (ε.hom.app W)))) =
      (freeSheaf J₁ (Φ.obj W)).obj.map (ε.hom.app W).op
        (homFreeSheafEquiv J₁ (Φ.obj W) (freeSheaf J₁ (Φ.obj W)) (𝟙 _)) := by
    rw [homFreeSheafEquiv_homFreePush, homFreeSheafEquiv_homFreePush,
      ← homFreeSheafEquiv_naturality, Category.comp_id]
    rfl
  refine Eq.trans ?_ (congrArg (fun t ↦ ((Functor.sheafPushforwardContinuousComp' ε Ab.{u + 1}
    J₃ J₂ J₁).hom.app (freeSheaf J₁ (Φ.obj W))).hom.app (op W) t) e1.symm)
  change _ = (freeSheaf J₁ (Φ.obj W)).obj.map (ε.inv.app W).op
    ((freeSheaf J₁ (Φ.obj W)).obj.map (ε.hom.app W).op _)
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, Iso.inv_hom_id_app, op_id,
    CategoryTheory.Functor.map_id]
  rfl

end Comp

end WeilConjectures.Etale
end

end
