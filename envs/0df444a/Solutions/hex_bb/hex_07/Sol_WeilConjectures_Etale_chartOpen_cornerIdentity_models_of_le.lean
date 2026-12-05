-- Prove2me | solution 1 for WeilConjectures.Etale.chartOpen_cornerIdentity_models_of_le
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T09:02:38.044492+00:00
-- url     : https://prove2.me/submissions/1f624154-767c-4c8f-9401-ca3a0babfcc0

import Mathlib
import Definitions.hex_5b.hex_38.Def_WeilConjectures_Etale_OpenCounitConst
import Definitions.hex_99.hex_b2.Def_WeilConjectures_PoincareDuality_TraceFKChartTopLevelsHeavy1
import Theorems.hex_98.hex_53.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelComplex_isLevel
import Theorems.hex_21.hex_1c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelShriek_isPrimary
import Theorems.hex_98.hex_0d.Thm_WeilConjectures_Etale_finiteFirst_isLE_composite
import Theorems.hex_bc.hex_3b.Thm_WeilConjectures_Etale_finiteFirst_isLE_second
import Theorems.hex_a6.hex_d0.Thm_WeilConjectures_Etale_finiteFirst_levelDiagram
import Theorems.hex_4d.hex_8c.Thm_WeilConjectures_Etale_finiteFirst_torsion_composite
import Theorems.hex_73.hex_8f.Thm_WeilConjectures_Etale_finiteFirst_torsion_second
import Theorems.hex_34.hex_44.Thm_WeilConjectures_Etale_lerayShriekCorner_assoc
import Theorems.hex_18.hex_16.Thm_WeilConjectures_Etale_lerayShriekCorner_crossNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.chartOpen_cornerIdentity_models_of_le`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem restriction_corner_assoc_app {D 𝒜 ℬ 𝒞 ℰ : Type*} [Category* D] [Category* 𝒜] [Category* ℬ] [Category* 𝒞]
    [Category* ℰ] (G : D ⥤ 𝒜) (R1 : 𝒜 ⥤ ℬ) (Rc : ℬ ⥤ ℰ) (Ra : ℬ ⥤ 𝒞) (RC : 𝒞 ⥤ ℰ) (RW : 𝒜 ⥤ ℰ)
    (RaW : 𝒜 ⥤ 𝒞) (E1 : G ⋙ RW ≅ G ⋙ R1 ⋙ Rc) (EG : (G ⋙ R1) ⋙ Rc ≅ (G ⋙ R1) ⋙ Ra ⋙ RC)
    (EW : G ⋙ RW ≅ G ⋙ RaW ⋙ RC) (cA : G ⋙ RaW ≅ G ⋙ R1 ⋙ Ra)
    (h : E1.hom ≫ (Functor.associator G R1 Rc).inv ≫ EG.hom ≫ (Functor.associator G R1 (Ra ⋙ RC)).hom =
      EW.hom ≫ (Functor.associator G RaW RC).inv ≫ Functor.whiskerRight cA.hom RC ≫
        (Functor.associator G (R1 ⋙ Ra) RC).hom ≫ Functor.whiskerLeft G (Functor.associator R1 Ra RC).hom)
    (x : D) :
    E1.hom.app x ≫ EG.hom.app x = EW.hom.app x ≫ RC.map (cA.hom.app x) := by
  have := congrArg (fun t => t.app x) h
  simpa using this

private theorem restriction_trace_chase {𝒳 𝒴 𝒮 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒮]
    (Rc : 𝒳 ⥤ 𝒮) (RC : 𝒴 ⥤ 𝒮) (Ra : 𝒳 ⥤ 𝒴) {x₁ x₂ : 𝒳} (κ : x₁ ⟶ x₂) {y zW : 𝒴}
    (σ : Ra.obj x₂ ⟶ y) (σW : zW ⟶ y) {s₀ : 𝒮} (e1 : s₀ ⟶ Rc.obj x₁) (eW : s₀ ⟶ RC.obj zW)
    (eG : Rc.obj x₁ ⟶ RC.obj (Ra.obj x₁)) (eX : Rc.obj x₂ ⟶ RC.obj (Ra.obj x₂)) (cA : zW ⟶ Ra.obj x₁)
    (h₁ : e1 ≫ eG = eW ≫ RC.map cA) (h₂ : Rc.map κ ≫ eX = eG ≫ RC.map (Ra.map κ))
    (h₃ : cA ≫ Ra.map κ ≫ σ = σW) :
    e1 ≫ Rc.map κ ≫ eX ≫ RC.map σ = eW ≫ RC.map σW := by
  rw [reassoc_of% h₂, reassoc_of% h₁, ← h₃]
  simp only [Functor.map_comp]

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- Identity of corners for the restriction of the chart trace to an open subset -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {W X Y S Pc PcW PC : Scheme.{0}} (w : S ⟶ Spec (.of K)) (ι : W ⟶ X) [IsOpenImmersion ι]
    (cj : X ⟶ Pc) [IsOpenImmersion cj] (cp : Pc ⟶ S) [IsProper cp]
    (cWj : W ⟶ PcW) [IsOpenImmersion cWj] (cWp : PcW ⟶ S) [IsProper cWp]
    {u : X ⟶ Y} [Flat u] [LocallyOfFinitePresentation u] (a : Model u) [IsFinite a.p]
    {uW : W ⟶ Y} [Flat uW] [LocallyOfFinitePresentation uW] (aW : Model uW)
    (Cj : Y ⟶ PC) [IsOpenImmersion Cj] (Cp : PC ⟶ S) [IsProper Cp]
    [LocallyOfFiniteType (cp ≫ w)] [LocallyOfFiniteType (cWp ≫ w)] [LocallyOfFiniteType (Cp ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace W]
    [IsLocallyNoetherian S] [IsLocallyNoetherian Y]
    (hc : LocallyProjective K cp) (hcW : LocallyProjective K cWp) (ha : LocallyProjective K a.p) (haW : LocallyProjective K aW.p) (hC : LocallyProjective K Cp)
    (hι : LocallyProjective K (𝟙 X))
    (h₁ : cWj ≫ cWp = ((ι ≫ 𝟙 X) ≫ cj) ≫ cp) (h₂ : cj ≫ cp = ((a.j ≫ a.p) ≫ Cj) ≫ Cp)
    (h₃ : cWj ≫ cWp = ((aW.j ≫ aW.p) ≫ Cj) ≫ Cp)
    (h₄ : aW.j ≫ aW.p = ((ι ≫ 𝟙 X) ≫ a.j) ≫ a.p) (d : ℕ)
    (hdc : ∀ s : S, topologicalKrullDim ↥((cj ≫ cp).base ⁻¹' {s}) ≤ (d + 0 : ℕ))
    (hdC : ∀ s : S, topologicalKrullDim ↥((Cj ≫ Cp).base ⁻¹' {s}) ≤ d)
    (hda : ∀ y : Y, topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hS : IsUnit (ℓ : Γ(S, ⊤))) (hY : IsUnit (ℓ : Γ(Y, ⊤)))
    [∀ x, ((lerayShriekAb ι (𝟙 X)).obj ((CurveTr.Dsh ℓ W ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb a.j a.p).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb aW.j aW.p).obj ((CurveTr.Dsh ℓ W ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ν : ℕ)
    (σW : (CurveTr.Dsh ℓ W ⋙ RfShriek.higher aW.j aW.p (2 * 0)).obj ν ⟶ (CurveTr.Dsh ℓ Y).obj ν)
    (hσW :
      (lerayShriekCorner (Cj ≫ Cp ≫ w) aW.j aW.p a.j a.p ι (𝟙 X) haW ha hι h₄ 0 0 ℓ hda hY
        (CurveTr.Dsh ℓ W) (constantLevelComplex_isLevel ℓ W)
        (fun x b => constantLevelShriek_isPrimary ℓ ι (𝟙 X) x b)).hom.app ν ≫
        (Functor.associator (CurveTr.Dsh ℓ W) (RfShriek.higher ι (𝟙 X) (2 * 0))
          (RfShriek.higher a.j a.p (2 * 0))).inv.app ν ≫
        (higher a 0).map (X := (CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) (2 * 0)).obj ν)
          (Y := (CurveTr.Dsh ℓ X).obj ν) ((openCounitLevels ℓ ι).app ν) ≫
        (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a) :
          CurveTr.Dsh ℓ X ⋙ higher a 0 ⟶ CurveTr.Dsh ℓ Y).app ν) = σW) :
    (@id (CurveTr.Dsh ℓ W ⋙ RfShriek.higher cWj cWp (2 * (d + 0)) ≅
          CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) (2 * 0) ⋙ RfShriek.higher cj cp (2 * (d + 0)))
        (lerayShriekCorner w cWj cWp cj cp ι (𝟙 X) hcW hc hι h₁ (d + 0) 0 ℓ hdc hS (CurveTr.Dsh ℓ W)
        (constantLevelComplex_isLevel ℓ W) (fun x b => constantLevelShriek_isPrimary ℓ ι (𝟙 X) x b))).hom.app ν ≫
      (Functor.associator (CurveTr.Dsh ℓ W) (RfShriek.higher ι (𝟙 X) (2 * 0))
        (RfShriek.higher cj cp (2 * (d + 0)))).inv.app ν ≫
      (RfShriek.higher cj cp (2 * (d + 0))).map (X := (CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) (2 * 0)).obj ν)
        (Y := (CurveTr.Dsh ℓ X).obj ν) ((openCounitLevels ℓ ι).app ν) ≫
      (lerayShriekCorner w cj cp Cj Cp a.j a.p hc hC ha h₂ d 0 ℓ hdC hS (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (fun x b => constantLevelShriek_isPrimary ℓ a.j a.p x b)).hom.app ν ≫
      (RfShriek.higher Cj Cp (2 * d)).map
        (((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a) :
          CurveTr.Dsh ℓ X ⋙ higher a 0 ⟶ CurveTr.Dsh ℓ Y).app ν) =
    (@id (CurveTr.Dsh ℓ W ⋙ RfShriek.higher cWj cWp (2 * (d + 0)) ≅
          CurveTr.Dsh ℓ W ⋙ RfShriek.higher aW.j aW.p (2 * 0) ⋙ RfShriek.higher Cj Cp (2 * d))
        (lerayShriekCorner w cWj cWp Cj Cp aW.j aW.p hcW hC haW h₃ d 0 ℓ hdC hS (CurveTr.Dsh ℓ W)
        (constantLevelComplex_isLevel ℓ W)
        (fun x b => constantLevelShriek_isPrimary ℓ aW.j aW.p x b))).hom.app ν ≫
      (RfShriek.higher Cj Cp (2 * d)).map σW := by

  replace hσW : (lerayShriekCorner (Cj ≫ Cp ≫ w) aW.j aW.p a.j a.p ι (𝟙 X) haW ha hι h₄ 0 0 ℓ hda hY
        (CurveTr.Dsh ℓ W) (constantLevelComplex_isLevel ℓ W)
        (fun x b => constantLevelShriek_isPrimary ℓ ι (𝟙 X) x b)).hom.app ν ≫
        (RfShriek.higher a.j a.p (2 * 0)).map (X := (CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) (2 * 0)).obj ν)
          (Y := (CurveTr.Dsh ℓ X).obj ν) ((openCounitLevels ℓ ι).app ν) ≫
        ((qfTraceConst a).app ((CurveTr.Lseq ℓ).obj ν) :
          (RfShriek.higher a.j a.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) = σW := by
    rw [← hσW]; simp only [Functor.associator_inv_app, Category.id_comp]; rfl
  suffices hold : (@id (CurveTr.Dsh ℓ W ⋙ RfShriek.higher cWj cWp (2 * (d + 0)) ≅
          CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) (2 * 0) ⋙ RfShriek.higher cj cp (2 * (d + 0)))
        (lerayShriekCorner w cWj cWp cj cp ι (𝟙 X) hcW hc hι h₁ (d + 0) 0 ℓ hdc hS (CurveTr.Dsh ℓ W)
        (constantLevelComplex_isLevel ℓ W) (fun x b => constantLevelShriek_isPrimary ℓ ι (𝟙 X) x b))).hom.app ν ≫
      (RfShriek.higher cj cp (2 * (d + 0))).map (X := (CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) (2 * 0)).obj ν)
        (Y := (CurveTr.Dsh ℓ X).obj ν) ((openCounitLevels ℓ ι).app ν) ≫
      (lerayShriekCorner w cj cp Cj Cp a.j a.p hc hC ha h₂ d 0 ℓ hdC hS (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (fun x b => constantLevelShriek_isPrimary ℓ a.j a.p x b)).hom.app ν ≫
      (RfShriek.higher Cj Cp (2 * d)).map
        ((qfTraceConst a).app ((CurveTr.Lseq ℓ).obj ν) :
          (RfShriek.higher a.j a.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) =
    (@id (CurveTr.Dsh ℓ W ⋙ RfShriek.higher cWj cWp (2 * (d + 0)) ≅
          CurveTr.Dsh ℓ W ⋙ RfShriek.higher aW.j aW.p (2 * 0) ⋙ RfShriek.higher Cj Cp (2 * d))
        (lerayShriekCorner w cWj cWp Cj Cp aW.j aW.p hcW hC haW h₃ d 0 ℓ hdC hS (CurveTr.Dsh ℓ W)
        (constantLevelComplex_isLevel ℓ W)
        (fun x b => constantLevelShriek_isPrimary ℓ aW.j aW.p x b))).hom.app ν ≫
      (RfShriek.higher Cj Cp (2 * d)).map σW by
    simp only [Functor.associator_inv_app, Category.id_comp]; exact hold
  haveI : ∀ x, ((lerayShriekAb a.j a.p).obj
      (((CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) (2 * 0)) ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_second ℓ ι (𝟙 X) a.j a.p ha 0 hda hY x
  haveI : ∀ x, ((lerayShriekAb a.j a.p).obj ((lerayShriekAb ι (𝟙 X)).obj
      ((CurveTr.Dsh ℓ W ⋙ Sp _ 0).obj x))).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_composite ℓ ι (𝟙 X) a.j a.p ha 0 hda hY x
  have hs1 := restriction_corner_assoc_app (CurveTr.Dsh ℓ W) (RfShriek.higher ι (𝟙 X) (2 * 0))
    (RfShriek.higher cj cp (2 * (d + 0))) (RfShriek.higher a.j a.p (2 * 0)) (RfShriek.higher Cj Cp (2 * d))
    (RfShriek.higher cWj cWp (2 * (d + 0))) (RfShriek.higher aW.j aW.p (2 * 0)) _ _ _ _
    (lerayShriekCorner_assoc w cWj cWp ι (𝟙 X) cj cp a.j a.p Cj Cp aW.j aW.p hcW hι hc ha hC haW
      h₁ h₂ h₃ h₄ d 0 ℓ hdc hdC hda hS hY (CurveTr.Dsh ℓ W) (constantLevelComplex_isLevel ℓ W)
      (finiteFirst_levelDiagram ℓ ι (𝟙 X)) (fun x b => constantLevelShriek_isPrimary ℓ ι (𝟙 X) x b)
      (fun x b => finiteFirst_torsion_second ℓ (Cj ≫ Cp ≫ w) ι (𝟙 X) a.j a.p aW.j aW.p hι ha haW h₄ x b)
      (fun x b => constantLevelShriek_isPrimary ℓ aW.j aW.p x b)
      (fun x b => finiteFirst_torsion_composite ℓ (Cj ≫ Cp ≫ w) ι (𝟙 X) a.j a.p aW.j aW.p hι ha haW h₄ x b)) ν
  have hs2 := lerayShriekCorner_crossNat w cj cp Cj Cp a.j a.p hc hC ha h₂ d 0 ℓ hdC hS
    (CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) (2 * 0)) (finiteFirst_levelDiagram ℓ ι (𝟙 X))
    (fun x b => finiteFirst_torsion_second ℓ (Cj ≫ Cp ≫ w) ι (𝟙 X) a.j a.p aW.j aW.p hι ha haW h₄ x b)
    (CurveTr.Dsh ℓ X) (constantLevelComplex_isLevel ℓ X)
    (fun x b => constantLevelShriek_isPrimary ℓ a.j a.p x b) (x₁ := ν) (x₂ := ν) ((openCounitLevels ℓ ι).app ν)
  have key := restriction_trace_chase (RfShriek.higher cj cp (2 * (d + 0))) (RfShriek.higher Cj Cp (2 * d))
    (RfShriek.higher a.j a.p (2 * 0)) (x₁ := (CurveTr.Dsh ℓ W ⋙ RfShriek.higher ι (𝟙 X) (2 * 0)).obj ν)
    (x₂ := (CurveTr.Dsh ℓ X).obj ν) ((openCounitLevels ℓ ι).app ν) (y := (Const Y).obj ((CurveTr.Lseq ℓ).obj ν))
    (zW := (CurveTr.Dsh ℓ W ⋙ RfShriek.higher aW.j aW.p (2 * 0)).obj ν)
    (s₀ := (CurveTr.Dsh ℓ W ⋙ RfShriek.higher cWj cWp (2 * (d + 0))).obj ν) _ _ _ _ _ _ _ hs1 hs2 hσW
  exact key

end WeilConjectures.Etale
end

end
