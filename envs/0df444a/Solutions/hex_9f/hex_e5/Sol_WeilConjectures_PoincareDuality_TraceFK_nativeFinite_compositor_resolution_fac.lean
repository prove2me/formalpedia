-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.nativeFinite_compositor_resolution_fac
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T07:57:08.472803+00:00
-- url     : https://prove2.me/submissions/6c00e484-4b3d-4d6e-a572-dc33328f51d5

import Mathlib
import Definitions.hex_13.hex_1c.Def_WeilConjectures_PoincareDuality_TraceFKNativeFiniteCompositorResolution
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Theorems.hex_6b.hex_cc.Thm_WeilConjectures_TraceFormula_Additivity_gammaP_app_quotient
import Theorems.hex_e8.hex_e1.Thm_WeilConjectures_TraceFormula_Additivity_pullQIso_eq_mapPlusQIso
import Theorems.hex_fa.hex_9a.Thm_WeilConjectures_PoincareDuality_TraceFK_exactPlusResolution_augmentation_square
import Theorems.hex_b5.hex_2f.Thm_WeilConjectures_PoincareDuality_TraceFK_rho_eq_nativeComposition_exact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.nativeFinite_compositor_resolution_fac`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.TraceFormula.Proj

section Rho

variable {C C' D : Type*} [Category* C] [Category* C'] [Category* D] [Abelian C] [Abelian C']
  [Abelian D] [HasDerivedCategory C] [HasDerivedCategory C'] [HasDerivedCategory D]
  (P : C ⥤ C') [P.Additive] {F : C ⥤ D} {F' : C' ⥤ D} [F.Additive] [F'.Additive]
  (γ : F ⟶ P ⋙ F')

end Rho

section RhoCx

variable {C C' D : Type*} [Category* C] [Category* C'] [Category* D] [Abelian C] [Abelian C']
  [Abelian D] [HasDerivedCategory C] [HasDerivedCategory C'] [HasDerivedCategory D]
  (P : C ⥤ C') [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]

variable [EnoughInjectives C] [EnoughInjectives C'] {F : C ⥤ D} {F' : C' ⥤ D} [F.Additive]
  [F'.Additive] (γ : F ⟶ P ⋙ F')

set_option backward.isDefEq.respectTransparency false in

@[reassoc]
lemma rhoCx_fac (L : CochainComplex.Plus C) :
    F.rightDerivedFunctorPlusUnit.app ((HomotopyCategory.Plus.quotient C).obj L) ≫ rhoCx P γ L =
      DerivedCategory.Plus.Qh.map ((HomotopyCategory.Plus.quotient D).map (gammaPlus P γ L)) ≫
        F'.rightDerivedFunctorPlusUnit.app
          ((HomotopyCategory.Plus.quotient C').obj (P.mapCochainComplexPlus.obj L)) := by
  rw [rhoCx, ← Category.assoc]
  erw [rho_fac P γ ((HomotopyCategory.Plus.quotient C).obj L)]
  rw [rhoUnit_app, gammaP_app_quotient]
  simp only [Category.assoc, ← Functor.map_comp]
  have : (pullFactors P).inv.app ((HomotopyCategory.Plus.quotient C).obj L) ≫
      (pullQIso P L).hom = 𝟙 _ := Iso.inv_hom_id_app _ _
  erw [this, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end RhoCx

section CompIso

variable {C₁ C₂ D : Type*}
  [Category* C₁]
  [Category* C₂]
  [Category* D]
  [Abelian C₁]
  [Abelian C₂]
  [Abelian D]
  [HasDerivedCategory C₁]
  [HasDerivedCategory C₂]
  [HasDerivedCategory D]
  [EnoughInjectives C₁]
  [EnoughInjectives C₂]
  (F : C₁ ⥤ C₂)
  [F.Additive]
  [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]
  (Γ₂ : C₂ ⥤ D)
  [Γ₂.Additive]
  (Γ₁ : C₁ ⥤ D)
  [Γ₁.Additive]
  (e : F ⋙ Γ₂ ≅ Γ₁)

end CompIso

end WeilConjectures.TraceFormula.Additivity
end

end

section

attribute [local instance] WeilConjectures.PoincareDuality.TraceFK.preservesInjectivePushforwardNativeFiniteCompositorResolution

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush injective_pushforward)
open WeilConjectures.TraceFormula.Additivity
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso functorHomotopyPlusIso_hom)
open WeilConjectures.CurveTrace.DerivedResolution (acyclicComplexIso acyclicComplexIso_naturality)
namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option maxHeartbeats 400000 in

/-- Composition with a finite pushforward on resolutions -/
theorem _root_.solution
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) :
    let SP := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let e := smallEtalePushforwardComp p q
    let LR := resolutionPlus R
    let J := exactMappedInjectiveResolution Pp R
    let d : resolutionPlus J ≅ Pp.mapCochainComplexPlus.obj LR :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso Pp R)
    let u := (rightDerivedExactNatIso Pp).hom.app (SP.obj F) ≫
      (exactPlusSingleNatIso Pp 0).hom.app F
    let γ := gammaPlus Pp e.inv LR
    (derivedPushCompositionNatIso p q).hom.app (SP.obj F) ≫
      (derivedPush q).map u ≫
      (derivedPushResolutionIso G J).hom ≫
      DerivedCategory.Plus.Q.map (G.mapCochainComplexPlus.map d.hom) =
    (derivedPushResolutionIso H R).hom ≫ DerivedCategory.Plus.Q.map γ := by
  intro SP Pp G H e LR J d u γ
  let PLR : CochainComplex.Plus (SmallEtaleAbelianSheaf Q) :=
    Pp.mapCochainComplexPlus.obj LR
  letI (i : ℤ) : Injective (LR.obj.X i) :=
    inferInstanceAs (Injective (R.cochainComplex.X i))
  letI (i : ℤ) : Injective (PLR.obj.X i) := by
    change Injective (Pp.obj (R.cochainComplex.X i))
    exact injective_pushforward p _
  letI (i : ℤ) : Injective ((resolutionPlus J).obj.X i) :=
    inferInstanceAs (Injective (J.cochainComplex.X i))
  let ρ : H.rightDerivedFunctorPlus ⟶ pullPlus Pp ⋙ G.rightDerivedFunctorPlus :=
    rho Pp e.inv
  let a := (exactPlusSingleNatIso Pp 0).hom.app F
  let t := toResolutionPlus R
  let cH := (acyclicComplexIso H LR).hom
  let cG := (acyclicComplexIso G PLR).hom
  let cJ := (acyclicComplexIso G (resolutionPlus J)).hom
  let Qd := DerivedCategory.Plus.Q.map d.hom
  let QGd := DerivedCategory.Plus.Q.map (G.mapCochainComplexPlus.map d.hom)
  have hρ := rho_eq_nativeComposition_exact Pp G H e (SP.obj F)
  have hc : (derivedPushCompositionNatIso p q).hom.app (SP.obj F) ≫
      G.rightDerivedFunctorPlus.map ((rightDerivedExactNatIso Pp).hom.app (SP.obj F)) =
      ρ.app (SP.obj F) := by
    simpa only [derivedPushCompositionNatIso, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Category.assoc] using hρ.symm
  have hu : (derivedPushCompositionNatIso p q).hom.app (SP.obj F) ≫
      G.rightDerivedFunctorPlus.map u =
      ρ.app (SP.obj F) ≫ G.rightDerivedFunctorPlus.map a := by
    dsimp only [u]
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hc]
  have hnG : G.rightDerivedFunctorPlus.map Qd ≫ cG = cJ ≫ QGd :=
    acyclicComplexIso_naturality G d.hom
  have hD : (derivedPushResolutionIso G J).hom ≫ QGd =
      G.rightDerivedFunctorPlus.map (toResolutionPlus J ≫ Qd) ≫ cG := by
    change (G.rightDerivedFunctorPlus.map (toResolutionPlus J) ≫ cJ) ≫ QGd = _
    calc
      _ = G.rightDerivedFunctorPlus.map (toResolutionPlus J) ≫ (cJ ≫ QGd) :=
        Category.assoc _ _ _
      _ = G.rightDerivedFunctorPlus.map (toResolutionPlus J) ≫
          (G.rightDerivedFunctorPlus.map Qd ≫ cG) := by rw [hnG]
      _ = _ := by rw [CategoryTheory.Functor.map_comp, Category.assoc]
  have hs : a ≫ toResolutionPlus J ≫ Qd =
      (pullPlus Pp).map t ≫ (mapPlusQIso Pp LR).hom :=
    exactPlusResolution_augmentation_square Pp R
  have hn : H.rightDerivedFunctorPlus.map t ≫
      ρ.app (DerivedCategory.Plus.Q.obj LR) =
      ρ.app (SP.obj F) ≫ G.rightDerivedFunctorPlus.map ((pullPlus Pp).map t) :=
    ρ.naturality t
  have hcore : ρ.app (DerivedCategory.Plus.Q.obj LR) ≫
      G.rightDerivedFunctorPlus.map (mapPlusQIso Pp LR).hom ≫ cG =
      cH ≫ DerivedCategory.Plus.Q.map γ := by
    rw [← pullQIso_eq_mapPlusQIso Pp LR, ← Category.assoc]
    change rhoCx Pp e.inv LR ≫ cG = cH ≫ DerivedCategory.Plus.Q.map γ
    let K := (HomotopyCategory.Plus.quotient (SmallEtaleAbelianSheaf P)).obj LR
    apply (cancel_epi (H.rightDerivedFunctorPlusUnit.app K)).mp
    rw [← Category.assoc, rhoCx_fac]
    simp only [cG, cH, acyclicComplexIso, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, asIso_inv, functorHomotopyPlusIso_hom,
      CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc,
      IsIso.hom_inv_id_assoc, IsIso.hom_inv_id, Category.id_comp]
    erw [IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]
    erw [Category.comp_id] <;> rfl
  calc
    _ = ρ.app (SP.obj F) ≫ G.rightDerivedFunctorPlus.map a ≫
        (derivedPushResolutionIso G J).hom ≫ QGd := by rw [reassoc_of% hu]
    _ = ρ.app (SP.obj F) ≫ G.rightDerivedFunctorPlus.map a ≫
        G.rightDerivedFunctorPlus.map (toResolutionPlus J ≫ Qd) ≫ cG := by rw [hD]
    _ = ρ.app (SP.obj F) ≫
        G.rightDerivedFunctorPlus.map (a ≫ toResolutionPlus J ≫ Qd) ≫ cG := by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    _ = ρ.app (SP.obj F) ≫
        G.rightDerivedFunctorPlus.map ((pullPlus Pp).map t ≫
          (mapPlusQIso Pp LR).hom) ≫ cG := by rw [hs]
    _ = (ρ.app (SP.obj F) ≫ G.rightDerivedFunctorPlus.map ((pullPlus Pp).map t)) ≫
        G.rightDerivedFunctorPlus.map (mapPlusQIso Pp LR).hom ≫ cG := by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
    _ = H.rightDerivedFunctorPlus.map t ≫
        (ρ.app (DerivedCategory.Plus.Q.obj LR) ≫
          G.rightDerivedFunctorPlus.map (mapPlusQIso Pp LR).hom ≫ cG) := by
      rw [← hn]
      simp only [Category.assoc]
    _ = H.rightDerivedFunctorPlus.map t ≫ cH ≫ DerivedCategory.Plus.Q.map γ := by
      rw [hcore]
    _ = _ := by
      change H.rightDerivedFunctorPlus.map t ≫ cH ≫ DerivedCategory.Plus.Q.map γ =
        (H.rightDerivedFunctorPlus.map t ≫ cH) ≫ DerivedCategory.Plus.Q.map γ
      exact (Category.assoc _ _ _).symm

end WeilConjectures.PoincareDuality.TraceFK
end

end
