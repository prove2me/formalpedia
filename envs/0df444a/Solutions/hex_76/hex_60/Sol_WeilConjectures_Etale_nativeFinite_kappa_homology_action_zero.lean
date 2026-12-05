-- Prove2me | solution 1 for WeilConjectures.Etale.nativeFinite_kappa_homology_action_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:06:17.858874+00:00
-- url     : https://prove2.me/submissions/5957c145-6169-4425-9e0b-1e6c526fec89

import Mathlib
import Definitions.hex_8a.hex_3d.Def_WeilConjectures_Etale_NativeFiniteKappaHomologyActionDegDefs
import Definitions.hex_36.hex_38.Def_WeilConjectures_Etale_O4e8e0
import Theorems.hex_9f.hex_e5.Thm_WeilConjectures_PoincareDuality_TraceFK_nativeFinite_compositor_resolution_fac
import Theorems.hex_fe.hex_3e.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedPlusReadNatIso_fac_resolution

attribute [local instance] WeilConjectures.Etale.preservesInjectivePushforwardNativeFiniteKappaHomologyAction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.nativeFinite_kappa_homology_action_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.TraceFormula.Additivity (gammaPlus)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem nativeHigher_read_resolution_zero
    {P S : Scheme.{0}} (f : P ⟶ S) {F : SmallEtaleAbelianSheaf P}
    (R : InjectiveResolution F) :
    ((rightDerivedPlusReadNatIso (smallEtalePushforward f) 0 ≪≫
      (higherDirectImageRightDerivedNatIso f 0).symm).hom.app F) ≫
        (o4e8e0 f R).hom =
      (derivedPushReadbackIso (smallEtalePushforward f) R 0).hom := by
  let a := rightDerivedPlusReadNatIso (smallEtalePushforward f) 0
  let b := higherDirectImageRightDerivedNatIso f 0
  let e := o4e8e0 f R
  let r := R.isoRightDerivedObj (smallEtalePushforward f) 0
  have ha := rightDerivedPlusReadNatIso_fac_resolution (smallEtalePushforward f) R 0
  have hb : b.hom.app F = e.hom ≫ r.inv := by
    change b.hom.app F = b.hom.app F ≫ r.hom ≫ r.inv
    rw [Iso.hom_inv_id, Category.comp_id]
  apply (cancel_mono r.inv).mp
  change ((a.hom.app F ≫ b.inv.app F) ≫ e.hom) ≫ r.inv = _
  calc
    _ = (a.hom.app F ≫ b.inv.app F) ≫ (e.hom ≫ r.inv) := Category.assoc _ _ _
    _ = (a.hom.app F ≫ b.inv.app F) ≫ b.hom.app F :=
      congrArg ((a.hom.app F ≫ b.inv.app F) ≫ ·) hb.symm
    _ = a.hom.app F := by
      erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    _ = _ := ha

/-- Action of $\kappa$ in degree zero through the chosen resolutions -/
theorem _root_.solution
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) :
    let SP := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0
    let H₂ := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) ((0 : ℕ) : ℤ)
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let LR := resolutionPlus R
    let J := exactMappedInjectiveResolution Pp R
    let d : resolutionPlus J ≅ Pp.mapCochainComplexPlus.obj LR :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso Pp R)
    let γ := gammaPlus Pp (smallEtalePushforwardComp p q).inv LR
    let w := γ ≫ G.mapCochainComplexPlus.map d.inv
    let tH := (pushHomologyExtendNatIsoReadback H 0).app R.cocomplex
    let tG := (pushHomologyExtendNatIsoReadback G 0).app J.cocomplex
    let Γ := tH.inv ≫ homologyMap w.hom ((0 : ℕ) : ℤ) ≫ tG.hom
    let a := rightDerivedPlusReadNatIso H 0 ≪≫
      (higherDirectImageRightDerivedNatIso (p ≫ q) 0).symm
    let b := rightDerivedPlusReadNatIso G 0 ≪≫
      (higherDirectImageRightDerivedNatIso q 0).symm
    let u := (rightDerivedExactNatIso Pp).hom.app (SP.obj F) ≫
      (exactPlusSingleNatIso Pp 0).hom.app F
    let α := (derivedPushCompositionNatIso p q).hom.app (SP.obj F) ≫
      (derivedPush q).map u
    let κ := a.inv.app F ≫ H₂.map α ≫ b.hom.app (Pp.obj F)
    κ ≫ (o4e8e0 q J).hom =
      (o4e8e0 (p ≫ q) R).hom ≫ Γ := by
  intro SP H₂ Pp G H LR J d γ w tH tG Γ a b u α κ
  let DH := derivedPushResolutionIso H R
  let DG := derivedPushResolutionIso G J
  let v := G.mapCochainComplexPlus.mapIso d
  let Qv := DerivedCategory.Plus.Q.mapIso v
  let cH := (cochainPlusHomologyNatIsoReadback (SmallEtaleAbelianSheaf S) 0).hom.app
    (H.mapCochainComplexPlus.obj LR)
  let cG := (cochainPlusHomologyNatIsoReadback (SmallEtaleAbelianSheaf S) 0).hom.app
    (G.mapCochainComplexPlus.obj (resolutionPlus J))
  have hn := nativeFinite_compositor_resolution_fac p q R
  have hcancel : DerivedCategory.Plus.Q.map w ≫ Qv.hom =
      DerivedCategory.Plus.Q.map γ := by
    change DerivedCategory.Plus.Q.map (γ ≫ v.inv) ≫
      DerivedCategory.Plus.Q.map v.hom = _
    rw [← CategoryTheory.Functor.map_comp, Category.assoc, v.inv_hom_id, Category.comp_id]
  have hD : α ≫ DG.hom = DH.hom ≫ DerivedCategory.Plus.Q.map w := by
    apply (cancel_mono Qv.hom).mp
    calc
      _ = DH.hom ≫ DerivedCategory.Plus.Q.map γ := by
        simpa only [α, SP, Pp, G, H, LR, J, d, u, γ, DH, DG, Qv, v,
          Functor.mapIso_hom, Category.assoc] using hn
      _ = _ := by rw [Category.assoc, hcancel]
  have hc := (cochainPlusHomologyNatIsoReadback (SmallEtaleAbelianSheaf S) 0).hom.naturality w
  change H₂.map (DerivedCategory.Plus.Q.map w) ≫ cG =
    cH ≫ homologyMap w.hom ((0 : ℕ) : ℤ) at hc
  have hRH : (derivedPushReadbackIso H R 0).hom = H₂.map DH.hom ≫ cH ≫ tH.hom := rfl
  have hRG : (derivedPushReadbackIso G J 0).hom = H₂.map DG.hom ≫ cG ≫ tG.hom := rfl
  have hread : H₂.map α ≫ (derivedPushReadbackIso G J 0).hom =
      (derivedPushReadbackIso H R 0).hom ≫ Γ := by
    calc
      _ = H₂.map (α ≫ DG.hom) ≫ cG ≫ tG.hom := by
        simp only [hRG, α, CategoryTheory.Functor.map_comp, Category.assoc]
      _ = H₂.map DH.hom ≫ H₂.map (DerivedCategory.Plus.Q.map w) ≫ cG ≫ tG.hom := by
        rw [hD, CategoryTheory.Functor.map_comp]
        simp only [Category.assoc]
      _ = H₂.map DH.hom ≫ cH ≫ homologyMap w.hom ((0 : ℕ) : ℤ) ≫ tG.hom := by
        rw [reassoc_of% hc]
      _ = _ := by
        rw [hRH]
        dsimp only [Γ]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have ha := nativeHigher_read_resolution_zero (p ≫ q) R
  have hb := nativeHigher_read_resolution_zero q J
  change (a.inv.app F ≫ H₂.map α ≫ b.hom.app (Pp.obj F)) ≫
    (o4e8e0 q J).hom = _
  calc
    _ = a.inv.app F ≫ H₂.map α ≫ (derivedPushReadbackIso G J 0).hom := by
      simp only [Category.assoc]
      rw [hb]
    _ = a.inv.app F ≫ ((derivedPushReadbackIso H R 0).hom ≫ Γ) := by rw [hread]
    _ = a.inv.app F ≫ (a.hom.app F ≫
        (o4e8e0 (p ≫ q) R).hom) ≫ Γ := by rw [← ha]
    _ = _ := by
      simpa only [Category.assoc] using
        (a.inv_hom_id_app_assoc F
          ((o4e8e0 (p ≫ q) R).hom ≫ Γ))

end WeilConjectures.Etale
end

end
