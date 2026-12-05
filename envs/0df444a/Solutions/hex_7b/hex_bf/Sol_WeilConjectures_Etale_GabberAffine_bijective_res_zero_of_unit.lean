-- Prove2me | solution 1 for WeilConjectures.Etale.GabberAffine.bijective_res_zero_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:54:52.692467+00:00
-- url     : https://prove2.me/submissions/c1f9bef3-8341-436a-9c9c-fa4e951eea23

import Mathlib
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.GabberAffine.bijective_res_zero_of_unit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.GabberAffine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u

variable {X Z : Scheme.{u}} (i : Z ⟶ X)

/-- Restriction to a closed subscheme is bijective in degree zero when the unit is bijective on global sections -/
theorem _root_.solution (F : SmallEtaleAbelianSheaf X)
    (hF : Function.Bijective (((smallEtalePullbackPushforwardAdjunction i).unit.app F).hom.app
      (op (topEtale X)))) :
    Function.Bijective (res i F 0) := by
  have hr : Function.Bijective (((smallEtalePullback i).obj F).obj.map (tZ i).op) :=
    ConcreteCategory.bijective_of_isIso _
  have hc : (res i F 0 : Ext _ F 0 → _) =
      (Ext.homEquiv₀.trans (homFreeSheafEquiv _ _ _)).symm ∘
        (((smallEtalePullback i).obj F).obj.map (tZ i).op ∘
          ((smallEtalePullbackPushforwardAdjunction i).unit.app F).hom.app (op (topEtale X))) ∘
        (Ext.homEquiv₀.trans (homFreeSheafEquiv _ _ _)) := by
    funext x
    obtain ⟨φ, rfl⟩ := Ext.homEquiv₀.symm.surjective x
    apply (Ext.homEquiv₀.trans (homFreeSheafEquiv _ _ _)).injective
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact (homFreeSheafEquiv_res_zero i F φ).trans (by
      rw [Equiv.trans_apply, Ext.homEquiv₀_symm_apply]
      congr 2
      exact (congrArg (homFreeSheafEquiv _ _ _) (Ext.homEquiv₀.apply_symm_apply φ)).symm)
  rw [hc]
  exact (Equiv.bijective _).comp ((hr.comp hF).comp (Equiv.bijective _))

end WeilConjectures.Etale.GabberAffine
end

end
