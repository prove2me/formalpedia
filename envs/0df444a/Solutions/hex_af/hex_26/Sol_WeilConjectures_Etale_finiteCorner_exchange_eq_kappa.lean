-- Prove2me | solution 1 for WeilConjectures.Etale.finiteCorner_exchange_eq_kappa
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T23:00:36.712015+00:00
-- url     : https://prove2.me/submissions/73872ace-79dd-4117-913d-d072079d3735

import Mathlib
import Theorems.hex_02.hex_c3.Thm_WeilConjectures_Etale_finiteFirst_isLE_first
import Theorems.hex_37.hex_23.Thm_WeilConjectures_Etale_finiteLerayTopRead_fac
import Theorems.hex_eb.hex_c4.Thm_WeilConjectures_Etale_lerayProjectiveCompositionNatIso_eq_throughOpen
import Theorems.hex_10.hex_09.Thm_WeilConjectures_Etale_lerayProjectiveEdgeNatIso_app
import Theorems.hex_73.hex_78.Thm_WeilConjectures_Etale_lerayShriekCorner_app
import Theorems.hex_c3.hex_f2.Thm_WeilConjectures_Etale_lerayThroughOpenIso_hom_app
import Theorems.hex_22.hex_d8.Thm_WeilConjectures_Etale_openExchange_degreeZero_core

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteCorner_exchange_eq_kappa`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance o4e8sqShriekLimits {X Y : Scheme.{0}} (j : X ⟶ Y) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

set_option backward.isDefEq.respectTransparency.types false in
private lemma o4e8sq_shriekHigher_app {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) (n : ℕ)
    (Λ : SmallEtaleAbelianSheaf X) :
    (shriekHigherNatIso j p n).hom.app Λ =
      (Hp (SmallEtaleAbelianSheaf S) (n : ℤ)).map ((derivedPush p).map ((exactPlusSingleNatIso (shriek j) 0).hom.app Λ)) ≫
        (rightDerivedPlusReadNatIso (smallEtalePushforward p) n ≪≫
          (higherDirectImageRightDerivedNatIso p n).symm).hom.app ((shriek j).obj Λ) := by
  simp only [shriekHigherNatIso, Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.comp_map]
  exact (Category.id_comp _).trans ((Category.id_comp _).trans (congrArg _ (Category.id_comp _)))

private lemma o4e8sq_mapmap_hom_inv {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] (R : 𝒜 ⥤ ℬ)
    (H : ℬ ⥤ 𝒞) {X Y : 𝒜} (e : X ≅ Y) : H.map (R.map e.hom) ≫ H.map (R.map e.inv) = 𝟙 _ := by
  simp [← Functor.map_comp]

private lemma o4e8sq_inv_eq_of_hom_eq {𝒞 : Type*} [Category* 𝒞] {X Y Z : 𝒞} (e : X ≅ Y) (f : X ⟶ Z) (g : Z ≅ Y)
    (fi : Z ⟶ X) (hf : f ≫ fi = 𝟙 _) (h : e.hom = f ≫ g.hom) : e.inv = g.inv ≫ fi := by
  rw [← cancel_epi e.hom, e.hom_inv_id, h, Category.assoc, g.hom_inv_id_assoc, hf]

private lemma o4e8sq_chase3 {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (R : 𝒟 ⥤ 𝒞)
    {X₀ X₁ : 𝒞} {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ Y₈ : 𝒟}
    (rpj : X₀ ⟶ X₁) (eqC : X₁ ⟶ X₁) (compJ : X₁ ⟶ R.obj Y₀) (cinv : Y₀ ⟶ Y₁) (cdi : Y₁ ⟶ Y₈) (Se : Y₈ ⟶ Y₂)
    (cdiS : Y₁ ⟶ Y₂) (eKinv : Y₂ ⟶ Y₃) (kθ : Y₃ ⟶ Y₄) (eK : Y₄ ⟶ Y₅) (Sθ : Y₅ ⟶ Y₆) (compS : X₀ ⟶ R.obj Y₇)
    (rpjD : Y₇ ⟶ Y₀) (Skθ : Y₂ ⟶ Y₅) (eKA : Y₃ ⟶ Y₂) (Sw : Y₈ ⟶ Y₆) (u : Y₇ ⟶ Y₆)
    (heq : eqC = 𝟙 _) (n1 : rpj ≫ compJ = compS ≫ R.map rpjD) (n2 : kθ ≫ eK = eKA ≫ Skθ)
    (hinv : eKinv ≫ eKA = 𝟙 _) (hc : cdiS = cdi ≫ Se) (hS : Sw = Se ≫ Skθ ≫ Sθ)
    (d : rpjD ≫ cinv ≫ cdi ≫ Sw = u) :
    rpj ≫ (eqC ≫ compJ ≫ R.map cinv) ≫ R.map cdiS ≫ R.map eKinv ≫ R.map kθ ≫ R.map eK ≫ R.map Sθ =
      compS ≫ R.map u := by
  subst heq hc hS d
  simp only [Category.id_comp, Category.assoc]
  rw [reassoc_of% n1]
  congr 1
  simp only [← Functor.map_comp, Category.assoc]
  rw [reassoc_of% n2, reassoc_of% hinv]

private lemma o4e8sq_chaseSd {𝒮 𝒟 : Type*} [Category* 𝒮] [Category* 𝒟] (H : ℤ → 𝒟 ⥤ 𝒮) (a b c : ℤ)
    (hab : a = b) (hbc : b = c) (hca : c = a)
    {D₀ D₁ D₂ D₃ D₄ D₅ D₆ D₇ : 𝒟} {Z₀ Z₁ Z₂ : 𝒮}
    (x₁ : D₀ ⟶ D₁) (x₂ : D₁ ⟶ D₂) (x₃ : D₂ ⟶ D₃) (x₄ : D₃ ⟶ D₄) (x₅ : D₄ ⟶ D₅) (x₆ : D₅ ⟶ D₆) (x₇ : D₆ ⟶ D₇)
    (y : D₀ ⟶ D₇) (h3 : x₁ ≫ x₂ ≫ x₃ ≫ x₄ ≫ x₅ ≫ x₆ ≫ x₇ = y)
    (Ehom : Z₀ ⟶ Z₁) (Rθ : Z₁ ⟶ Z₂) (θjpInv : Z₀ ⟶ (H a).obj D₁) (bPinv : Z₀ ⟶ (H a).obj D₀)
    (e1 : (H a).obj D₁ ⟶ (H b).obj D₁) (HC : (H b).obj D₁ ⟶ (H b).obj D₂) (TR : (H b).obj D₂ ⟶ (H c).obj D₃)
    (eKinv : (H c).obj D₃ ⟶ (H c).obj D₄) (e2 : (H c).obj D₄ ⟶ (H a).obj D₄) (dθ : (H a).obj D₄ ⟶ (H a).obj D₅)
    (θkq : (H a).obj D₅ ⟶ Z₁) (bQk : (H a).obj D₆ ⟶ Z₁) (bQp : (H a).obj D₇ ⟶ Z₂)
    (H2α : (H a).obj D₀ ⟶ (H a).obj D₇)
    (hb : Ehom = θjpInv ≫ e1 ≫ HC ≫ TR ≫ eKinv ≫ e2 ≫ dθ ≫ θkq)
    (t1 : θjpInv = bPinv ≫ (H a).map x₁) (he1 : e1 = eqToHom (by rw [hab])) (hHC : HC = (H b).map x₂)
    (hTR : TR = (H b).map x₃ ≫ eqToHom (by rw [hbc])) (hK : eKinv = (H c).map x₄)
    (he2 : e2 = eqToHom (by rw [hca])) (hd : dθ = (H a).map x₅) (t2 : θkq = (H a).map x₆ ≫ bQk)
    (t3 : bQk ≫ Rθ = (H a).map x₇ ≫ bQp) (hα : H2α = (H a).map y) :
    Ehom ≫ Rθ = bPinv ≫ H2α ≫ bQp := by
  subst hb t1 he1 hHC hTR hK he2 hd t2 hα
  subst hab hbc
  rw [← h3]
  simp only [eqToHom_refl, Functor.map_comp, Category.assoc, Category.id_comp, t3]

set_option backward.isDefEq.respectTransparency.types false in

/-- Two identifications of the finite corner coincide in degree $2d$ -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {U M P Y Q S : Scheme.{0}}
    (w : S ⟶ Spec (.of K)) (ℓ : ℕ) [Fact ℓ.Prime] [TopologicalSpace.NoetherianSpace U]
    (i : U ⟶ M) [IsOpenImmersion i] [QuasiCompact i] (t : M ⟶ P) [IsOpenImmersion t]
    (p : P ⟶ Q) [IsFinite p] (hpP : LocallyProjective K p)
    (r : M ⟶ Y) [IsFinite r] (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (hA : IsPullback t r p k)
    [LocallyOfFiniteType ((p ≫ q) ≫ w)] [LocallyOfFiniteType (q ≫ w)] [IsLocallyNoetherian S]
    (hp : LocallyProjective K (p ≫ q)) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (hfac : (i ≫ t) ≫ (p ≫ q) = ((i ≫ r) ≫ k) ≫ q) (d : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d) (hS : IsUnit (ℓ : Γ(S, ⊤))) (ν : ℕ) :
    haveI : ∀ x, ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
      fun x => finiteFirst_isLE_first ℓ i r x
    let F := (shriek (i ≫ t)).obj ((CurveTr.Dsh ℓ U).obj ν)
    let SP := Sp (SmallEtaleAbelianSheaf P) 0
    let H := Hp (SmallEtaleAbelianSheaf S) ((2 * d : ℕ) : ℤ)
    let Pp := smallEtalePushforward p
    let a := rightDerivedPlusReadNatIso (smallEtalePushforward (p ≫ q)) (2 * d) ≪≫
      (higherDirectImageRightDerivedNatIso (p ≫ q) (2 * d)).symm
    let b := rightDerivedPlusReadNatIso (smallEtalePushforward q) (2 * d) ≪≫
      (higherDirectImageRightDerivedNatIso q (2 * d)).symm
    let u := (rightDerivedExactNatIso Pp).hom.app (SP.obj F) ≫ (exactPlusSingleNatIso Pp 0).hom.app F
    let α := (derivedPushCompositionNatIso p q).hom.app (SP.obj F) ≫ (derivedPush q).map u
    (lerayShriekCorner w (i ≫ t) (p ≫ q) k q i r hp hq hr hfac d 0 ℓ hd hS (CurveTr.Dsh ℓ U)
        (constantLevelComplex_isLevel ℓ U) (fun x b => constantLevelShriek_isPrimary ℓ i r x b)).hom.app ν ≫
      (higherDirectImage q (2 * d)).map ((sq10Exchange i t r p k hA).app ((CurveTr.Dsh ℓ U).obj ν)) =
    a.inv.app F ≫ H.map α ≫ b.hom.app (Pp.obj F) := by
  dsimp only
  have : ∀ x, ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_first ℓ i r x
  have hb := lerayShriekCorner_app w (i ≫ t) (p ≫ q) k q i r hp hq hr hfac d 0 ℓ hd hS (CurveTr.Dsh ℓ U)
    (constantLevelComplex_isLevel ℓ U) (fun x b => constantLevelShriek_isPrimary ℓ i r x b) ν
  rw [lerayProjectiveEdgeNatIso_app] at hb
  simp only [Category.assoc] at hb
  have ha := lerayProjectiveCompositionNatIso_eq_throughOpen w (i ≫ t) p k q i r hp hq hr hpP hfac t hA rfl
    (CurveTr.Dsh ℓ U ⋙ Sp _ 0) (constantLevelComplex_isLevel ℓ U)
  have hCn : (lerayProjectiveCompositionNatIso w (i ≫ t) (p ≫ q) k q i r hp hq hr hfac (CurveTr.Dsh ℓ U ⋙ Sp _ 0)
      (constantLevelComplex_isLevel ℓ U)).hom =
      (lerayThroughOpenIso t r p hpP k hA i q (CurveTr.Dsh ℓ U ⋙ Sp _ 0)
        (constantLevelComplex_isLevel ℓ U)).hom := by
    rw [ha, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.id_comp]
  have hC := (NatTrans.congr_app hCn ν).trans (lerayThroughOpenIso_hom_app t r p hpP k hA i q
    (CurveTr.Dsh ℓ U ⋙ Sp _ 0) (constantLevelComplex_isLevel ℓ U) ν)
  have h5 := finiteLerayTopRead_fac i r k q hq ℓ d hd hS ν
  have hdd := openExchange_degreeZero_core ℓ i t r p hpP k hA ν
  have tj := o4e8sq_shriekHigher_app (i ≫ t) (p ≫ q) (2 * (d + 0)) ((CurveTr.Dsh ℓ U).obj ν)
  have tk := o4e8sq_shriekHigher_app k q (2 * d) ((RfShriek.higher i r (2 * 0)).obj ((CurveTr.Dsh ℓ U).obj ν))
  have t1 := o4e8sq_inv_eq_of_hom_eq ((shriekHigherNatIso (i ≫ t) (p ≫ q) (2 * (d + 0))).app ((CurveTr.Dsh ℓ U).obj ν)) _
    ((rightDerivedPlusReadNatIso (smallEtalePushforward (p ≫ q)) (2 * (d + 0)) ≪≫
      (higherDirectImageRightDerivedNatIso (p ≫ q) (2 * (d + 0))).symm).app ((shriek (i ≫ t)).obj ((CurveTr.Dsh ℓ U).obj ν)))
    ((Hp _ ((2 * (d + 0) : ℕ) : ℤ)).map ((derivedPush (p ≫ q)).map
      ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).inv.app ((CurveTr.Dsh ℓ U).obj ν))))
    (o4e8sq_mapmap_hom_inv (derivedPush (p ≫ q)) (Hp _ ((2 * (d + 0) : ℕ) : ℤ))
      ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).app ((CurveTr.Dsh ℓ U).obj ν)))
    tj
  generalize exactPlusSingleNatIso (shriek k) 0 = η at hb tk
  have n1 := (derivedPushCompositionNatIso p q).hom.naturality
    ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).inv.app ((CurveTr.Dsh ℓ U).obj ν))
  simp only [Functor.comp_map] at n1
  have n2 := η.hom.naturality
    ((shriekHigherNatIso i r (2 * 0)).hom.app ((CurveTr.Dsh ℓ U).obj ν))
  simp only [Functor.comp_map] at n2
  have hinv := η.inv_hom_id_app
    ((Hp _ ((2 * 0 : ℕ) : ℤ)).obj ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj ν)))
  have t3 := (rightDerivedPlusReadNatIso (smallEtalePushforward q) (2 * d) ≪≫
    (higherDirectImageRightDerivedNatIso q (2 * d)).symm).hom.naturality
      ((sq10Exchange i t r p k hA).app ((CurveTr.Dsh ℓ U).obj ν))
  simp only [Functor.comp_map] at t3
  have : ∀ x : ℕ, ((((CurveTr.Dsh ℓ U ⋙ Sp _ 0) ⋙ lerayShriekAb i r) ⋙
    WeilConjectures.TraceFormula.Additivity.pullPlus (shriek k)).obj x).IsLE 0 :=
    constantFiniteLerayInput_isLE ℓ i r k
  have : ∀ x : ℕ, ((((CurveTr.Dsh ℓ U ⋙ Sp _ 0) ⋙ lerayShriekAb i r) ⋙
    WeilConjectures.TraceFormula.Additivity.pullPlus (shriek k)).obj x).IsGE 0 :=
    constantFiniteLerayInput_isGE ℓ i r k
  have h3 := o4e8sq_chase3 (derivedPush q)
    ((derivedPush (p ≫ q)).map ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).inv.app ((CurveTr.Dsh ℓ U).obj ν)))
    (𝟙 _)
    ((derivedPushCompositionNatIso p q).hom.app
      ((WeilConjectures.TraceFormula.Additivity.pullPlus (shriek (i ≫ t))).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj ν)))
    ((lerayOpenExchangeNatIso t r p hpP k hA i (CurveTr.Dsh ℓ U ⋙ Sp _ 0)
      (constantLevelComplex_isLevel ℓ U)).inv.app ν)
    ((concentratedDiagramIso (((CurveTr.Dsh ℓ U ⋙ Sp _ 0) ⋙ lerayShriekAb i r) ⋙
      WeilConjectures.TraceFormula.Additivity.pullPlus (shriek k)) 0).hom.app ν)
    ((Sp _ 0).map ((exactPlusHomologyNatIso (shriek k) 0).hom.app
      (((CurveTr.Dsh ℓ U ⋙ Sp _ 0) ⋙ lerayShriekAb i r).obj ν)))
    _
    (η.inv.app
      ((Hp _ ((2 * 0 : ℕ) : ℤ)).obj ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj ν))))
    ((WeilConjectures.TraceFormula.Additivity.pullPlus (shriek k)).map
      ((Sp _ 0).map ((shriekHigherNatIso i r (2 * 0)).hom.app ((CurveTr.Dsh ℓ U).obj ν))))
    (η.hom.app ((RfShriek.higher i r (2 * 0)).obj ((CurveTr.Dsh ℓ U).obj ν)))
    ((Sp _ 0).map ((sq10Exchange i t r p k hA).app ((CurveTr.Dsh ℓ U).obj ν)))
    ((derivedPushCompositionNatIso p q).hom.app ((Sp _ 0).obj ((shriek (i ≫ t)).obj ((CurveTr.Dsh ℓ U).obj ν))))
    ((derivedPush p).map ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).inv.app ((CurveTr.Dsh ℓ U).obj ν)))
    ((Sp _ 0).map ((shriek k).map ((shriekHigherNatIso i r (2 * 0)).hom.app ((CurveTr.Dsh ℓ U).obj ν))))
    (η.hom.app
      ((Hp _ ((2 * 0 : ℕ) : ℤ)).obj ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj ν))))
    ((Sp _ 0).map ((exactPlusHomologyNatIso (shriek k) 0).hom.app
      (((CurveTr.Dsh ℓ U ⋙ Sp _ 0) ⋙ lerayShriekAb i r).obj ν) ≫
      (shriek k).map ((shriekHigherNatIso i r (2 * 0)).hom.app ((CurveTr.Dsh ℓ U).obj ν)) ≫
      (sq10Exchange i t r p k hA).app ((CurveTr.Dsh ℓ U).obj ν)))
    ((rightDerivedExactNatIso (smallEtalePushforward p)).hom.app ((Sp _ 0).obj ((shriek (i ≫ t)).obj ((CurveTr.Dsh ℓ U).obj ν))) ≫
      (exactPlusSingleNatIso (smallEtalePushforward p) 0).hom.app ((shriek (i ≫ t)).obj ((CurveTr.Dsh ℓ U).obj ν)))
    rfl n1 n2 hinv rfl
    ((CategoryTheory.Functor.map_comp _ _ _).trans (congrArg _ (CategoryTheory.Functor.map_comp _ _ _))) hdd
  refine o4e8sq_chaseSd (fun n => Hp (SmallEtaleAbelianSheaf S) n) ((2 * d : ℕ) : ℤ) (((2 * 0 : ℕ) : ℤ) + 2 * (d : ℤ))
    (2 * (d : ℤ)) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
    _ _ _ _ _ _ _ _ h3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb t1 rfl
    (congrArg (Hp _ _).map (hC.trans (Category.id_comp _).symm)) ?_ rfl rfl rfl tk t3.symm rfl
  refine Eq.trans ?_ h5
  refine congrArg (fun e : (_ : ℕ ⥤ _) ≅ _ => NatTrans.app e.hom ν) ?_
  rfl

end WeilConjectures.Etale
end

end
