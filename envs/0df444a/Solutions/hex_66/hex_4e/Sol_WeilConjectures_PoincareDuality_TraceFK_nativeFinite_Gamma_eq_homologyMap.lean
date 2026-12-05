-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.nativeFinite_Gamma_eq_homologyMap
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:06:49.112152+00:00
-- url     : https://prove2.me/submissions/e0328362-a2a8-46c2-bfbd-07f7c1657f44

import Mathlib
import Definitions.hex_9d.hex_1d.Def_WeilConjectures_PoincareDuality_TraceFKNativeFiniteGammaHomology
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Theorems.hex_99.hex_7e.Thm_WeilConjectures_CurveTrace_mapExtendIso_comp_hom
import Theorems.hex_e0.hex_26.Thm_WeilConjectures_CurveTrace_mapExtendIso_transformation
import Theorems.hex_34.hex_ad.Thm_WeilConjectures_PoincareDuality_TraceFK_extendPush_hom_eq_mapExtend

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.nativeFinite_Gamma_eq_homologyMap`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesInjectivePushforwardNativeFiniteGammaHomology

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex Opposite
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (gammaPlus)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso mapExtendIso mapExtendIso_comp_hom mapExtendIso_transformation)
namespace WeilConjectures.PoincareDuality.TraceFK
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Composition with a finite pushforward as a homology map -/
theorem _root_.solution
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) :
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
    let m : (H.mapHomologicalComplex (.up ℕ)).obj R.cocomplex ⟶
        (G.mapHomologicalComplex (.up ℕ)).obj J.cocomplex :=
      (NatTrans.mapHomologicalComplex (smallEtalePushforwardComp p q).inv (.up ℕ)).app R.cocomplex
    Γ = homologyMap m 2 := by
  intro Pp G H LR J d γ w tH tG Γ m
  let EH := (extendPushNatIso H).app R.cocomplex
  let EG := (extendPushNatIso G).app J.cocomplex
  let rH := (extendReadNatIsoReadback (SmallEtaleAbelianSheaf S) 2).app
    ((H.mapHomologicalComplex (.up ℕ)).obj R.cocomplex)
  let rG := (extendReadNatIsoReadback (SmallEtaleAbelianSheaf S) 2).app
    ((G.mapHomologicalComplex (.up ℕ)).obj J.cocomplex)
  have hE₀ : w.hom ≫ (mapExtendIso G J.cocomplex).hom =
      (mapExtendIso H R.cocomplex).hom ≫ extendMap m ComplexShape.embeddingUpNat := by
    have h := mapExtendIso_transformation (smallEtalePushforwardComp p q).inv R.cocomplex
    rw [mapExtendIso_comp_hom Pp G R.cocomplex] at h
    change ((NatTrans.mapHomologicalComplex (smallEtalePushforwardComp p q).inv (.up ℤ)).app
        (R.cocomplex.extend ComplexShape.embeddingUpNat) ≫
      (G.mapHomologicalComplex (.up ℤ)).map (mapExtendIso Pp R.cocomplex).hom) ≫
        (mapExtendIso G J.cocomplex).hom = _
    exact (Category.assoc _ _ _).trans h
  have hE : w.hom ≫ EG.hom = EH.hom ≫ extendMap m ComplexShape.embeddingUpNat := by
    dsimp only [EH, EG]
    rw [extendPush_hom_eq_mapExtend, extendPush_hom_eq_mapExtend]
    exact hE₀
  have htH : tH.hom = homologyMap EH.hom (2 : ℤ) ≫ rH.hom := by
    change (𝟙 _ ≫ homologyMap EH.hom (2 : ℤ) ≫ 𝟙 _ ≫ rH.hom) = _
    simp only [Category.id_comp, Category.comp_id]
  have htG : tG.hom = homologyMap EG.hom (2 : ℤ) ≫ rG.hom := by
    change (𝟙 _ ≫ homologyMap EG.hom (2 : ℤ) ≫ 𝟙 _ ≫ rG.hom) = _
    simp only [Category.id_comp, Category.comp_id]
  have hmap := congrArg (fun a ↦ homologyMap a (2 : ℤ)) hE
  simp only [HomologicalComplex.homologyMap_comp] at hmap
  have hn := (extendReadNatIsoReadback (SmallEtaleAbelianSheaf S) 2).hom.naturality m
  change homologyMap (extendMap m ComplexShape.embeddingUpNat) (2 : ℤ) ≫ rG.hom =
    rH.hom ≫ homologyMap m 2 at hn
  apply (cancel_epi tH.hom).mp
  change tH.hom ≫ (tH.inv ≫ homologyMap w.hom (2 : ℤ) ≫ tG.hom) =
    tH.hom ≫ homologyMap m 2
  rw [Iso.hom_inv_id_assoc, htH, htG]
  calc
    _ = (homologyMap w.hom (2 : ℤ) ≫ homologyMap EG.hom (2 : ℤ)) ≫ rG.hom :=
      (Category.assoc _ _ _).symm
    _ = (homologyMap EH.hom (2 : ℤ) ≫
        homologyMap (extendMap m ComplexShape.embeddingUpNat) (2 : ℤ)) ≫ rG.hom :=
      congrArg (· ≫ rG.hom) hmap
    _ = _ := by rw [Category.assoc, hn, ← Category.assoc]

end WeilConjectures.PoincareDuality.TraceFK
end

end
