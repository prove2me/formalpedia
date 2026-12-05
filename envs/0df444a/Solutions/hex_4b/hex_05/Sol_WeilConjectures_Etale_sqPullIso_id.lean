-- Prove2me | solution 1 for WeilConjectures.Etale.sqPullIso_id
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:45:14.385349+00:00
-- url     : https://prove2.me/submissions/a7328edc-c2a4-4c22-a164-c43be2feb29d

import Mathlib
import Definitions.hex_a3.hex_e1.Def_WeilConjectures_TraceFormula_AdditivityLinkBase
import Theorems.hex_00.hex_23.Thm_WeilConjectures_Etale_TraceFlat_pullbackComp_left_id
import Theorems.hex_4e.hex_69.Thm_WeilConjectures_Etale_pullbackComp_right_id
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.sqPullIso_id`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

variable {Z X Y Z₂ : Scheme.{0}} (i : Z ⟶ X) (σ : Y ⟶ X) (i₂ : Z₂ ⟶ Y) (τ : Z₂ ⟶ Z)
  (hsq : i₂ ≫ σ = τ ≫ i)

lemma sqPullIso_hom : (sqPullIso i σ i₂ τ hsq).hom = (smallEtalePullbackComp τ i).inv ≫
    (pullbackCongr hsq.symm).hom ≫ (smallEtalePullbackComp i₂ σ).hom := rfl

lemma sqPullIso_hom_app_aux (F : SmallEtaleAbelianSheaf X) : (sqPullIso i σ i₂ τ hsq).hom.app F =
    (smallEtalePullbackComp τ i).inv.app F ≫
      ((pullbackCongr hsq.symm).hom ≫ (smallEtalePullbackComp i₂ σ).hom).app F := by
  rw [sqPullIso_hom]; rfl

variable [IsClosedImmersion i] [IsClosedImmersion i₂]

end WeilConjectures.TraceFormula.Additivity
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (sqPullIso pullbackCongr)
open WeilConjectures.Etale.TraceFlat (pullbackComp_left_id)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.Etale

local notation "PB" => smallEtalePullback

section Faisceaux

variable {X Y X' : Scheme.{0}}

/-- The pullback square isomorphism for the identity square -/
theorem _root_.solution (vX : X' ⟶ X) (hsq : 𝟙 X' ≫ vX = vX ≫ 𝟙 X)
    (F : SmallEtaleAbelianSheaf X) :
    (sqPullIso (𝟙 X) vX (𝟙 X') vX hsq).hom.app F ≫ (smallEtalePullbackId X').hom.app ((PB vX).obj F) =
      (PB vX).map ((smallEtalePullbackId X).hom.app F) := by
  have r := congr_app (pullbackComp_right_id vX) F
  have l := congr_app (pullbackComp_left_id vX) F
  simp only [NatTrans.comp_app, Iso.trans_inv, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
    Functor.leftUnitor_inv_app, Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app,
    Functor.rightUnitor_inv_app, Category.id_comp, eqToHom_app] at r l
  rw [WeilConjectures.TraceFormula.Additivity.sqPullIso_hom_app_aux]
  rw [← cancel_epi (eqToHom (congrArg (fun a : X' ⟶ X ↦ (PB a).obj F) (Category.comp_id vX).symm) ≫
    (smallEtalePullbackComp vX (𝟙 X)).hom.app F)]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [reassoc_of% r, ← Functor.map_comp, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id]
  simp only [NatTrans.comp_app, pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc,
    Category.assoc]
  rw [reassoc_of% l, Iso.inv_hom_id_app]
  rfl

end Faisceaux

end WeilConjectures.Etale
end

end
