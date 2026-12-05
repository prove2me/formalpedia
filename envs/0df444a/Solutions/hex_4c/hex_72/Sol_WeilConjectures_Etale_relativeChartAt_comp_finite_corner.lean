-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartAt_comp_finite_corner
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T08:24:09.044055+00:00
-- url     : https://prove2.me/submissions/d9b5d652-df85-4375-98e6-45bc7693afc1

import Mathlib
import Definitions.hex_40.hex_58.Def_WeilConjectures_Etale_FiniteChartCornerHeavy
import Definitions.hex_56.hex_f5.Def_WeilConjectures_Etale_RelativeChartAtHeavy
import Theorems.hex_98.hex_0d.Thm_WeilConjectures_Etale_finiteFirst_isLE_composite
import Theorems.hex_bc.hex_3b.Thm_WeilConjectures_Etale_finiteFirst_isLE_second
import Theorems.hex_a6.hex_d0.Thm_WeilConjectures_Etale_finiteFirst_levelDiagram
import Theorems.hex_4d.hex_8c.Thm_WeilConjectures_Etale_finiteFirst_torsion_composite
import Theorems.hex_73.hex_8f.Thm_WeilConjectures_Etale_finiteFirst_torsion_second
import Theorems.hex_26.hex_58.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_eq_shriekCorner
import Theorems.hex_60.hex_6b.Thm_WeilConjectures_Etale_lerayNative_qfTraceConst_comp
import Theorems.hex_34.hex_44.Thm_WeilConjectures_Etale_lerayShriekCorner_assoc
import Theorems.hex_18.hex_16.Thm_WeilConjectures_Etale_lerayShriekCorner_crossNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartAt_comp_finite_corner`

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

private theorem fc_assoc_app {D 𝒜 ℬ 𝒞 ℰ : Type*} [Category* D] [Category* 𝒜] [Category* ℬ] [Category* 𝒞]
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

private theorem fc_trace_chase {𝒳 𝒴 𝒮 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒮]
    (Rc : 𝒳 ⥤ 𝒮) (RC : 𝒴 ⥤ 𝒮) (Ra : 𝒳 ⥤ 𝒴) {x₁ x₂ : 𝒳} (κ : x₁ ⟶ x₂) {y zW : 𝒴}
    (σ : Ra.obj x₂ ⟶ y) (σW : zW ⟶ y) {s₀ : 𝒮} (e1 : s₀ ⟶ Rc.obj x₁) (eW : s₀ ⟶ RC.obj zW)
    (eG : Rc.obj x₁ ⟶ RC.obj (Ra.obj x₁)) (eX : Rc.obj x₂ ⟶ RC.obj (Ra.obj x₂)) (cA : zW ⟶ Ra.obj x₁)
    (h₁ : e1 ≫ eG = eW ≫ RC.map cA) (h₂ : Rc.map κ ≫ eX = eG ≫ RC.map (Ra.map κ))
    (h₃ : cA ≫ Ra.map κ ≫ σ = σW) :
    e1 ≫ Rc.map κ ≫ eX ≫ RC.map σ = eW ≫ RC.map σW := by
  rw [reassoc_of% h₂, reassoc_of% h₁, ← h₃]
  simp only [Functor.map_comp]

set_option backward.isDefEq.respectTransparency.types false in

private theorem fc_cornerIdentity {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {X' X Y S Pc Pc' PC : Scheme.{0}} (w : S ⟶ Spec (.of K)) {b : X' ⟶ X} (m : Model b) [IsFinite m.p]
    (cj : X ⟶ Pc) [IsOpenImmersion cj] (cp : Pc ⟶ S) [IsProper cp]
    (c'j : X' ⟶ Pc') [IsOpenImmersion c'j] (c'p : Pc' ⟶ S) [IsProper c'p]
    {u : X ⟶ Y} [Flat u] [LocallyOfFinitePresentation u] (a : Model u) [IsFinite a.p]
    {u' : X' ⟶ Y} [Flat u'] [LocallyOfFinitePresentation u'] (a' : Model u')
    (Cj : Y ⟶ PC) [IsOpenImmersion Cj] (Cp : PC ⟶ S) [IsProper Cp]
    [LocallyOfFiniteType (cp ≫ w)] [LocallyOfFiniteType (c'p ≫ w)] [LocallyOfFiniteType (Cp ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    [IsLocallyNoetherian S] [IsLocallyNoetherian Y]
    (hc : LocallyProjective K cp) (hc' : LocallyProjective K c'p) (ha : LocallyProjective K a.p)
    (ha' : LocallyProjective K a'.p) (hC : LocallyProjective K Cp) (hm : LocallyProjective K m.p)
    (h₁ : c'j ≫ c'p = ((m.j ≫ m.p) ≫ cj) ≫ cp) (h₂ : cj ≫ cp = ((a.j ≫ a.p) ≫ Cj) ≫ Cp)
    (h₃ : c'j ≫ c'p = ((a'.j ≫ a'.p) ≫ Cj) ≫ Cp)
    (h₄ : a'.j ≫ a'.p = ((m.j ≫ m.p) ≫ a.j) ≫ a.p) (d : ℕ)
    (hdc : ∀ s : S, topologicalKrullDim ↥((cj ≫ cp).base ⁻¹' {s}) ≤ (d + 0 : ℕ))
    (hdC : ∀ s : S, topologicalKrullDim ↥((Cj ≫ Cp).base ⁻¹' {s}) ≤ d)
    (hda : ∀ y : Y, topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hS : IsUnit (ℓ : Γ(S, ⊤))) (hY : IsUnit (ℓ : Γ(Y, ⊤)))
    [∀ x, ((lerayShriekAb m.j m.p).obj ((CurveTr.Dsh ℓ X' ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb a.j a.p).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb a'.j a'.p).obj ((CurveTr.Dsh ℓ X' ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ν : ℕ) (σm : (CurveTr.Dsh ℓ X' ⋙ RfShriek.higher m.j m.p (2 * 0)).obj ν ⟶ (CurveTr.Dsh ℓ X).obj ν)
    (σW : (CurveTr.Dsh ℓ X' ⋙ RfShriek.higher a'.j a'.p (2 * 0)).obj ν ⟶ (Const Y).obj ((CurveTr.Lseq ℓ).obj ν))
    (hσW :
      (lerayShriekCorner (Cj ≫ Cp ≫ w) a'.j a'.p a.j a.p m.j m.p ha' ha hm h₄ 0 0 ℓ hda hY
        (CurveTr.Dsh ℓ X') (constantLevelComplex_isLevel ℓ X')
        (fun x b => constantLevelShriek_isPrimary ℓ m.j m.p x b)).hom.app ν ≫
        (RfShriek.higher a.j a.p (2 * 0)).map (X := (CurveTr.Dsh ℓ X' ⋙ RfShriek.higher m.j m.p (2 * 0)).obj ν)
          (Y := (CurveTr.Dsh ℓ X).obj ν) σm ≫
        ((qfTraceConst a).app ((CurveTr.Lseq ℓ).obj ν) :
          (RfShriek.higher a.j a.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) = σW) :
    (@id (CurveTr.Dsh ℓ X' ⋙ RfShriek.higher c'j c'p (2 * (d + 0)) ≅
          CurveTr.Dsh ℓ X' ⋙ RfShriek.higher m.j m.p (2 * 0) ⋙ RfShriek.higher cj cp (2 * (d + 0)))
        (lerayShriekCorner w c'j c'p cj cp m.j m.p hc' hc hm h₁ (d + 0) 0 ℓ hdc hS (CurveTr.Dsh ℓ X')
        (constantLevelComplex_isLevel ℓ X') (fun x b => constantLevelShriek_isPrimary ℓ m.j m.p x b))).hom.app ν ≫
      (RfShriek.higher cj cp (2 * (d + 0))).map (X := (CurveTr.Dsh ℓ X' ⋙ RfShriek.higher m.j m.p (2 * 0)).obj ν)
        (Y := (CurveTr.Dsh ℓ X).obj ν) σm ≫
      (lerayShriekCorner w cj cp Cj Cp a.j a.p hc hC ha h₂ d 0 ℓ hdC hS (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (fun x b => constantLevelShriek_isPrimary ℓ a.j a.p x b)).hom.app ν ≫
      (RfShriek.higher Cj Cp (2 * d)).map
        ((qfTraceConst a).app ((CurveTr.Lseq ℓ).obj ν) :
          (RfShriek.higher a.j a.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) =
    (@id (CurveTr.Dsh ℓ X' ⋙ RfShriek.higher c'j c'p (2 * (d + 0)) ≅
          CurveTr.Dsh ℓ X' ⋙ RfShriek.higher a'.j a'.p (2 * 0) ⋙ RfShriek.higher Cj Cp (2 * d))
        (lerayShriekCorner w c'j c'p Cj Cp a'.j a'.p hc' hC ha' h₃ d 0 ℓ hdC hS (CurveTr.Dsh ℓ X')
        (constantLevelComplex_isLevel ℓ X')
        (fun x b => constantLevelShriek_isPrimary ℓ a'.j a'.p x b))).hom.app ν ≫
      (RfShriek.higher Cj Cp (2 * d)).map σW := by
  have : ∀ x, ((lerayShriekAb a.j a.p).obj
      (((CurveTr.Dsh ℓ X' ⋙ RfShriek.higher m.j m.p (2 * 0)) ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_second ℓ m.j m.p a.j a.p ha 0 hda hY x
  have : ∀ x, ((lerayShriekAb a.j a.p).obj ((lerayShriekAb m.j m.p).obj
      ((CurveTr.Dsh ℓ X' ⋙ Sp _ 0).obj x))).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_composite ℓ m.j m.p a.j a.p ha 0 hda hY x
  have hs1 := fc_assoc_app (CurveTr.Dsh ℓ X') (RfShriek.higher m.j m.p (2 * 0))
    (RfShriek.higher cj cp (2 * (d + 0))) (RfShriek.higher a.j a.p (2 * 0)) (RfShriek.higher Cj Cp (2 * d))
    (RfShriek.higher c'j c'p (2 * (d + 0))) (RfShriek.higher a'.j a'.p (2 * 0)) _ _ _ _
    (lerayShriekCorner_assoc w c'j c'p m.j m.p cj cp a.j a.p Cj Cp a'.j a'.p hc' hm hc ha hC ha'
      h₁ h₂ h₃ h₄ d 0 ℓ hdc hdC hda hS hY (CurveTr.Dsh ℓ X') (constantLevelComplex_isLevel ℓ X')
      (finiteFirst_levelDiagram ℓ m.j m.p) (fun x b => constantLevelShriek_isPrimary ℓ m.j m.p x b)
      (fun x b => finiteFirst_torsion_second ℓ (Cj ≫ Cp ≫ w) m.j m.p a.j a.p a'.j a'.p hm ha ha' h₄ x b)
      (fun x b => constantLevelShriek_isPrimary ℓ a'.j a'.p x b)
      (fun x b => finiteFirst_torsion_composite ℓ (Cj ≫ Cp ≫ w) m.j m.p a.j a.p a'.j a'.p hm ha ha' h₄ x b)) ν
  have hs2 := lerayShriekCorner_crossNat w cj cp Cj Cp a.j a.p hc hC ha h₂ d 0 ℓ hdC hS
    (CurveTr.Dsh ℓ X' ⋙ RfShriek.higher m.j m.p (2 * 0)) (finiteFirst_levelDiagram ℓ m.j m.p)
    (fun x b => finiteFirst_torsion_second ℓ (Cj ≫ Cp ≫ w) m.j m.p a.j a.p a'.j a'.p hm ha ha' h₄ x b)
    (CurveTr.Dsh ℓ X) (constantLevelComplex_isLevel ℓ X)
    (fun x b => constantLevelShriek_isPrimary ℓ a.j a.p x b) (x₁ := ν) (x₂ := ν) σm
  have key := fc_trace_chase (RfShriek.higher cj cp (2 * (d + 0))) (RfShriek.higher Cj Cp (2 * d))
    (RfShriek.higher a.j a.p (2 * 0)) (x₁ := (CurveTr.Dsh ℓ X' ⋙ RfShriek.higher m.j m.p (2 * 0)).obj ν)
    (x₂ := (CurveTr.Dsh ℓ X).obj ν) σm (y := (Const Y).obj ((CurveTr.Lseq ℓ).obj ν))
    (zW := (CurveTr.Dsh ℓ X' ⋙ RfShriek.higher a'.j a'.p (2 * 0)).obj ν)
    (s₀ := (CurveTr.Dsh ℓ X' ⋙ RfShriek.higher c'j c'p (2 * (d + 0))).obj ν) _ _ _ _ _ _ _ hs1 hs2 hσW
  exact key

private theorem fc_shape {D ℰ 𝒜 ℬ 𝒞 : Type*} [Category* D] [Category* ℰ] [Category* 𝒜] [Category* ℬ]
    [Category* 𝒞] (L : D ⥤ ℰ) (K₀ : ℰ ⥤ 𝒜) (Ra : 𝒜 ⥤ ℬ) (K₁ : ℰ ⥤ ℬ) (RC : ℬ ⥤ 𝒞) (Rc : 𝒜 ⥤ 𝒞)
    {H : D ⥤ 𝒞} (E : (L ⋙ K₀) ⋙ Rc ≅ (L ⋙ K₀) ⋙ Ra ⋙ RC) (q : K₀ ⋙ Ra ⟶ K₁) (T : (L ⋙ K₁) ⋙ RC ⟶ H)
    (x : D) :
    (E.hom ≫ (Functor.associator (L ⋙ K₀) Ra RC).inv ≫
        Functor.whiskerRight ((Functor.associator L K₀ Ra).hom ≫ Functor.whiskerLeft L q) RC ≫ T).app x =
      E.hom.app x ≫ RC.map (q.app (L.obj x)) ≫ T.app x := by
  simp

private theorem fc_final {𝒮 : Type*} [Category* 𝒮] {s₀ s₁ s₂ s₃ t : 𝒮}
    {y : 𝒮} (e1 : s₀ ⟶ s₁) (k : s₁ ⟶ s₂) (eX : s₂ ⟶ s₃) (σ : s₃ ⟶ y) (eW : s₀ ⟶ t) (σW : t ⟶ y)
    {z : 𝒮} (T : y ⟶ z) (h : e1 ≫ k ≫ eX ≫ σ = eW ≫ σW) :
    e1 ≫ k ≫ eX ≫ σ ≫ T = eW ≫ σW ≫ T := by
  simp only [← Category.assoc] at h ⊢; rw [h]

set_option backward.isDefEq.respectTransparency.types false in

private theorem fc_read (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] (u : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    {f : X ⟶ Spec (.of A)} (hf : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f)
    (c : Model f) (hc : LocallyProjective K c.p)
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin d) A)))]
    [LocallyOfFiniteType (c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (C.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    (hfac : c.j ≫ c.p = ((a.j ≫ a.p) ≫ C.j) ≫ C.p)
    (hdC : ∀ s : Spec (.of A), topologicalKrullDim ↥((C.j ≫ C.p).base ⁻¹' {s}) ≤ d)
    (hda : ∀ y : Spec (.of (MvPolynomial (Fin d) A)), topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hY : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin d) A)), ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    [∀ x, ((lerayShriekAb a.j a.p).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)] (ν : ℕ) :
    (relativeChartAt ℓ hℓ A d u a ha C hC hf c hc).app ν =
      (@id (CurveTr.Dsh ℓ X ⋙ RfShriek.higher c.j c.p (2 * (d + 0)) ≅
          CurveTr.Dsh ℓ X ⋙ RfShriek.higher a.j a.p (2 * 0) ⋙ RfShriek.higher C.j C.p (2 * d))
        (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p C.j C.p a.j a.p hc hC ha hfac
          d 0 ℓ hdC hS (CurveTr.Dsh ℓ X) (constantLevelComplex_isLevel ℓ X)
          (fun x b => constantLevelShriek_isPrimary ℓ a.j a.p x b))).hom.app ν ≫
        (RfShriek.higher C.j C.p (2 * d)).map ((qfTraceConst a).app ((CurveTr.Lseq ℓ).obj ν) :
          (RfShriek.higher a.j a.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ _) ≫
        (relativeAffineSpaceTop ℓ hℓ A d C hC).hom.app ν := by
  have h1 : relativeChartAt ℓ hℓ A d u a ha C hC hf c hc =
      ((lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p C.j C.p a.j a.p hc hC ha
          hfac d 0 ℓ hdC hda hY hS :
          CurveTr.Dsh ℓ X ⋙ RfShriek.higher c.j c.p (2 * d) ≅
            CurveTr.Dsh ℓ X ⋙ higher a 0 ⋙ RfShriek.higher C.j C.p (2 * d)).hom ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight ((Functor.associator _ _ _).hom ≫
          Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a)) (RfShriek.higher C.j C.p (2 * d)) ≫
        (relativeAffineSpaceTop ℓ hℓ A d C hC).hom) := rfl
  rw [h1, lerayNativeLevelsNatIso_eq_shriekCorner]
  exact fc_shape _ _ _ _ _ _ _ _ _ ν

set_option backward.isDefEq.respectTransparency.types false in
private theorem fc_compatibility (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X X' : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    {b : X' ⟶ X} [Flat b] [LocallyOfFinitePresentation b] [LocallyQuasiFinite b] (m : Model b) [IsFinite m.p] (hm : LocallyProjective K m.p)
    {f : X ⟶ Spec (.of A)} (c : Model f) (hc : LocallyProjective K c.p)
    {f' : X' ⟶ Spec (.of A)} (c' : Model f') (hc' : LocallyProjective K c'.p)
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin d) A)))]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    (hY : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin d) A)), ⊤)))
    (hdc : ∀ s : Spec (.of A), topologicalKrullDim ↥((c.j ≫ c.p).base ⁻¹' {s}) ≤ (d + 0 : ℕ))
    (h₁ : c'.j ≫ c'.p = ((m.j ≫ m.p) ≫ c.j) ≫ c.p)
    [∀ x, ((lerayShriekAb m.j m.p).obj ((CurveTr.Dsh ℓ X' ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ν : ℕ)
    (E : CurveTr.Dsh ℓ X' ⋙ higher c' (2 * d) ≅
      CurveTr.Dsh ℓ X' ⋙ RfShriek.higher m.j m.p 0 ⋙ RfShriek.higher c.j c.p (2 * d))
    (hE : E = (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K A)))
      c'.j c'.p c.j c.p m.j m.p hc' hc hm h₁ (d + 0) 0 ℓ hdc hS (CurveTr.Dsh ℓ X')
      (constantLevelComplex_isLevel ℓ X') (fun x b => constantLevelShriek_isPrimary ℓ m.j m.p x b))) :
    ∀ (u : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f)
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))))) (hC : LocallyProjective K C.p)
    (u' : X' ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u'] [LocallyOfFinitePresentation u'] [LocallyQuasiFinite u'] (_ : b ≫ u = u')
    (hu'f : u' ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f')
    (a' : Model u') [IsFinite a'.p] (ha' : LocallyProjective K a'.p),
    E.hom.app ν ≫ (RfShriek.higher c.j c.p (2 * d)).map
        ((qfTraceConst m).app ((CurveTr.Lseq ℓ).obj ν) :
          (RfShriek.higher m.j m.p 0).obj ((CurveTr.Dsh ℓ X').obj ν) ⟶ (CurveTr.Dsh ℓ X).obj ν) ≫
        (relativeChartAt ℓ hℓ A d u a ha C hC hu c hc).app ν =
      (relativeChartAt ℓ hℓ A d u' a' ha' C hC hu'f c' hc').app ν := by
  intro u _ _ _ hu a _ ha C hC u' _ _ _ hu' hu'f a' _ ha'
  have : ∀ x, ((lerayShriekAb a.j a.p).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_first ℓ a.j a.p x
  have : ∀ x, ((lerayShriekAb a'.j a'.p).obj ((CurveTr.Dsh ℓ X' ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_first ℓ a'.j a'.p x
  have : SmoothOfRelativeDimension d (C.j ≫ C.p) := C.fac.symm ▸ relativePolynomial_smooth A d
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (f := u)
  have hdC (s : Spec (.of A)) : topologicalKrullDim ↥((C.j ≫ C.p).base ⁻¹' {s}) ≤ d :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (C.j ≫ C.p) d s
  have hda (y : Spec (.of (MvPolynomial (Fin d) A))) :
      topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ (0 : ℕ) := by
    have hfin : LocallyQuasiFinite (a.j ≫ a.p) := a.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite u)
    have hdis := (a.j ≫ a.p).isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((a.j ≫ a.p).base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hda' (y : Spec (.of (MvPolynomial (Fin d) A))) :
      topologicalKrullDim ↥((a'.j ≫ a'.p).base ⁻¹' {y}) ≤ (0 : ℕ) := by
    rw [a'.fac]
    have hdis := u'.isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥(u'.base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hdm (y : X) : topologicalKrullDim ↥((m.j ≫ m.p).base ⁻¹' {y}) ≤ (0 : ℕ) := by
    rw [m.fac]
    have hdis := b.isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥(b.base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hfacX : c.j ≫ c.p = ((a.j ≫ a.p) ≫ C.j) ≫ C.p := by
    rw [c.fac, a.fac, Category.assoc, C.fac, hu]
  have hfac' : c'.j ≫ c'.p = ((a'.j ≫ a'.p) ≫ C.j) ≫ C.p := by
    rw [c'.fac, a'.fac, Category.assoc, C.fac, hu'f]
  have h₄ : a'.j ≫ a'.p = ((m.j ≫ m.p) ≫ a.j) ≫ a.p := by
    rw [a'.fac, m.fac, Category.assoc, a.fac, hu']
  have hYX : IsUnit (ℓ : Γ(X, ⊤)) := isUnit_natCast (u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) ℓ hℓ
  have : IsSeparated (C.j ≫ C.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [← Category.assoc, C.fac]; infer_instance
  have h13 := lerayNative_qfTraceConst_comp ℓ (C.j ≫ C.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) m a a' ha' ha hm h₄ hda hdm hYX hY ν
  rw [lerayNativeLevelsNatIso_eq_shriekCorner] at h13
  have hq := fc_cornerIdentity ℓ (Spec.map (CommRingCat.ofHom (algebraMap K A))) m c.j c.p c'.j c'.p a a' C.j C.p hc hc' ha ha' hC hm h₁ hfacX hfac' h₄ d
    hdc hdC hda hS hY ν _ _ h13
  rw [hE, fc_read ℓ hℓ A d u a ha C hC hu c hc hfacX hdC hda hY hS ν,
    fc_read ℓ hℓ A d u' a' ha' C hC hu'f c' hc' hfac' hdC hda' hY hS ν]
  have hTrace := fc_final _ _ _ _ _ _ ((relativeAffineSpaceTop ℓ hℓ A d C hC).hom.app ν) hq
  dsimp only [id, Nat.add_zero, Nat.mul_zero, Functor.comp_obj, higher] at hTrace ⊢
  exact hTrace

set_option backward.isDefEq.respectTransparency.types false in

/-- (Var 3) with $e=0$ for the chart trace, with the explicit Leray corner -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X X' : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    (b : X' ⟶ X) [Flat b] [LocallyOfFinitePresentation b] [LocallyQuasiFinite b]
    (m : Model b) [IsFinite m.p] (hm : LocallyProjective K m.p)
    {f : X ⟶ Spec (.of A)} (c : Model f) (hc : LocallyProjective K c.p)
    (hdf : ∀ s : Spec (.of A), topologicalKrullDim ↥(f.base ⁻¹' {s}) ≤ d)
    {f' : X' ⟶ Spec (.of A)} (hf' : b ≫ f = f') (c' : Model f') (hc' : LocallyProjective K c'.p) (ν : ℕ) :
    ∀ (u : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
        [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
        (hu : u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f)
        (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
        (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))))) (hC : LocallyProjective K C.p)
        (u' : X' ⟶ Spec (.of (MvPolynomial (Fin d) A)))
        [Flat u'] [LocallyOfFinitePresentation u'] [LocallyQuasiFinite u'] (_ : b ≫ u = u')
        (hu'f : u' ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) = f')
        (a' : Model u') [IsFinite a'.p] (ha' : LocallyProjective K a'.p),
        (finiteChartCorner ℓ hℓ A d b m hm c hc hdf hf' c' hc').hom.app ν ≫ (RfShriek.higher c.j c.p (2 * d)).map
            ((qfTraceConst m).app ((CurveTr.Lseq ℓ).obj ν) :
              (RfShriek.higher m.j m.p 0).obj ((CurveTr.Dsh ℓ X').obj ν) ⟶ (CurveTr.Dsh ℓ X).obj ν) ≫
            (relativeChartAt ℓ hℓ A d u a ha C hC hu c hc).app ν =
          (relativeChartAt ℓ hℓ A d u' a' ha' C hC hu'f c' hc').app ν := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin d) A))) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin d) A))))
  have : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)) := isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K A))) ℓ hℓ
  have hY : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin d) A)), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) ≫ Spec.map (CommRingCat.ofHom (algebraMap K A))) ℓ hℓ
  have hdc : ∀ s : Spec (.of A), topologicalKrullDim ↥((c.j ≫ c.p).base ⁻¹' {s}) ≤ (d + 0 : ℕ) := by
    intro s; rw [c.fac]; exact hdf s
  have h₁ : c'.j ≫ c'.p = ((m.j ≫ m.p) ≫ c.j) ≫ c.p := by
    rw [c'.fac, m.fac, Category.assoc, c.fac, hf']
  have : ∀ x, ((lerayShriekAb m.j m.p).obj ((CurveTr.Dsh ℓ X' ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_first ℓ m.j m.p x
  exact fc_compatibility ℓ hℓ A d m hm c hc c' hc' hS hY hdc h₁ ν (finiteChartCorner ℓ hℓ A d b m hm c hc hdf hf' c' hc') rfl

end WeilConjectures.Etale
end

end
