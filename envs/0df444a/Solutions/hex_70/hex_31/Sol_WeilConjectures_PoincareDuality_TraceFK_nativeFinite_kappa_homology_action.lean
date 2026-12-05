-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.nativeFinite_kappa_homology_action
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:06:52.004827+00:00
-- url     : https://prove2.me/submissions/e9498f32-a869-4387-9b47-f0403e34782c

import Mathlib
import Definitions.hex_d7.hex_52.Def_WeilConjectures_PoincareDuality_TraceFKNativeFiniteKappaHomologyAction
import Theorems.hex_db.hex_07.Thm_WeilConjectures_PoincareDuality_TraceFK_higherDirectImageRightDerivedNatIso_fac_resolution
import Theorems.hex_9f.hex_e5.Thm_WeilConjectures_PoincareDuality_TraceFK_nativeFinite_compositor_resolution_fac
import Theorems.hex_fe.hex_3e.Thm_WeilConjectures_PoincareDuality_TraceFK_rightDerivedPlusReadNatIso_fac_resolution

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.nativeFinite_kappa_homology_action`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesInjectivePushforwardNativeFiniteKappaHomologyAction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.TraceFormula.Additivity (gammaPlus)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)
namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem nativeHigher_read_resolution
    {P S : Scheme.{0}} (f : P ⟶ S) {F : SmallEtaleAbelianSheaf P}
    (R : InjectiveResolution F) :
    ((rightDerivedPlusReadNatIso (smallEtalePushforward f) 2 ≪≫
      (higherDirectImageRightDerivedNatIso f 2).symm).hom.app F) ≫
        (higherDirectImageIsoHomology f R 1).hom =
      (derivedPushReadbackIso (smallEtalePushforward f) R 2).hom := by
  let a := rightDerivedPlusReadNatIso (smallEtalePushforward f) 2
  let b := higherDirectImageRightDerivedNatIso f 2
  let e := higherDirectImageIsoHomology f R 1
  let r := R.isoRightDerivedObj (smallEtalePushforward f) 2
  have ha := rightDerivedPlusReadNatIso_fac_resolution (smallEtalePushforward f) R 2
  have hb := higherDirectImageRightDerivedNatIso_fac_resolution f R 1
  apply (cancel_mono r.inv).mp
  change ((a.hom.app F ≫ b.inv.app F) ≫ e.hom) ≫ r.inv = _
  calc
    _ = (a.hom.app F ≫ b.inv.app F) ≫ (e.hom ≫ r.inv) := Category.assoc _ _ _
    _ = (a.hom.app F ≫ b.inv.app F) ≫ b.hom.app F :=
      congrArg ((a.hom.app F ≫ b.inv.app F) ≫ ·) hb.symm
    _ = a.hom.app F := by
      erw [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    _ = _ := ha

/-- The derived comparison with a finite pushforward on homology -/
theorem _root_.solution
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) :
    let SP := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0
    let H₂ := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) 2
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let LR := resolutionPlus R
    let J := exactMappedInjectiveResolution Pp R
    let d : resolutionPlus J ≅ Pp.mapCochainComplexPlus.obj LR :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso Pp R)
    let γ := gammaPlus Pp (smallEtalePushforwardComp p q).inv LR
    let w := γ ≫ G.mapCochainComplexPlus.map d.inv
    let tH := (pushHomologyExtendNatIsoReadback H 2).app R.cocomplex
    let tG := (pushHomologyExtendNatIsoReadback G 2).app J.cocomplex
    let Γ := tH.inv ≫ homologyMap w.hom 2 ≫ tG.hom
    let a := rightDerivedPlusReadNatIso H 2 ≪≫
      (higherDirectImageRightDerivedNatIso (p ≫ q) 2).symm
    let b := rightDerivedPlusReadNatIso G 2 ≪≫
      (higherDirectImageRightDerivedNatIso q 2).symm
    let u := (rightDerivedExactNatIso Pp).hom.app (SP.obj F) ≫
      (exactPlusSingleNatIso Pp 0).hom.app F
    let α := (derivedPushCompositionNatIso p q).hom.app (SP.obj F) ≫
      (derivedPush q).map u
    let κ := a.inv.app F ≫ H₂.map α ≫ b.hom.app (Pp.obj F)
    κ ≫ (higherDirectImageIsoHomology q J 1).hom =
      (higherDirectImageIsoHomology (p ≫ q) R 1).hom ≫ Γ := by
  intro SP H₂ Pp G H LR J d γ w tH tG Γ a b u α κ
  let DH := derivedPushResolutionIso H R
  let DG := derivedPushResolutionIso G J
  let v := G.mapCochainComplexPlus.mapIso d
  let Qv := DerivedCategory.Plus.Q.mapIso v
  let cH := (cochainPlusHomologyNatIsoReadback (SmallEtaleAbelianSheaf S) 2).hom.app
    (H.mapCochainComplexPlus.obj LR)
  let cG := (cochainPlusHomologyNatIsoReadback (SmallEtaleAbelianSheaf S) 2).hom.app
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
  have hc := (cochainPlusHomologyNatIsoReadback (SmallEtaleAbelianSheaf S) 2).hom.naturality w
  change H₂.map (DerivedCategory.Plus.Q.map w) ≫ cG =
    cH ≫ homologyMap w.hom 2 at hc
  have hRH : (derivedPushReadbackIso H R 2).hom = H₂.map DH.hom ≫ cH ≫ tH.hom := rfl
  have hRG : (derivedPushReadbackIso G J 2).hom = H₂.map DG.hom ≫ cG ≫ tG.hom := rfl
  have hread : H₂.map α ≫ (derivedPushReadbackIso G J 2).hom =
      (derivedPushReadbackIso H R 2).hom ≫ Γ := by
    calc
      _ = H₂.map (α ≫ DG.hom) ≫ cG ≫ tG.hom := by
        simp only [hRG, α, CategoryTheory.Functor.map_comp, Category.assoc]
      _ = H₂.map DH.hom ≫ H₂.map (DerivedCategory.Plus.Q.map w) ≫ cG ≫ tG.hom := by
        rw [hD, CategoryTheory.Functor.map_comp]
        simp only [Category.assoc]
      _ = H₂.map DH.hom ≫ cH ≫ homologyMap w.hom 2 ≫ tG.hom := by
        rw [reassoc_of% hc]
      _ = _ := by
        rw [hRH]
        dsimp only [Γ]
        simp only [Category.assoc, Iso.hom_inv_id_assoc] <;> rfl
  have ha := nativeHigher_read_resolution (p ≫ q) R
  have hb := nativeHigher_read_resolution q J
  change (a.inv.app F ≫ H₂.map α ≫ b.hom.app (Pp.obj F)) ≫
    (higherDirectImageIsoHomology q J 1).hom = _
  calc
    _ = a.inv.app F ≫ H₂.map α ≫ (derivedPushReadbackIso G J 2).hom := by
      simp only [Category.assoc]
      rw [hb]
    _ = a.inv.app F ≫ ((derivedPushReadbackIso H R 2).hom ≫ Γ) := by rw [hread]
    _ = a.inv.app F ≫ (a.hom.app F ≫
        (higherDirectImageIsoHomology (p ≫ q) R 1).hom) ≫ Γ := by rw [← ha]
    _ = _ := by
      simpa only [Category.assoc] using
        (a.inv_hom_id_app_assoc F
          ((higherDirectImageIsoHomology (p ≫ q) R 1).hom ≫ Γ))

end WeilConjectures.PoincareDuality.TraceFK
end

end
