-- Prove2me | solution 1 for WeilConjectures.Etale.openProperRestrictIso_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T11:01:44.991632+00:00
-- url     : https://prove2.me/submissions/23e0670f-2acc-4ea1-b04a-e02589e06e7c

import Mathlib
import Definitions.hex_2e.hex_ec.Def_WeilConjectures_Etale_OpenProperRestrictIsoZeroDefs
import Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
import Theorems.hex_64.hex_7a.Thm_WeilConjectures_Etale_lerayOpenRestrict_hom_app
import Theorems.hex_d2.hex_ec.Thm_WeilConjectures_Etale_openShriekUnitNatIso_single
import Theorems.hex_dd.hex_44.Thm_WeilConjectures_Etale_pullPlusShriekComp_single
import Theorems.hex_f9.hex_de.Thm_WeilConjectures_Homological_exactRightBaseChangeIso_of_exact
import Theorems.hex_b3.hex_c3.Thm_WeilConjectures_Homological_plusSquareIso_single

attribute [local instance] WeilConjectures.Etale.sq1eShriekLimits WeilConjectures.Etale.sq10cShriekFiniteLimits WeilConjectures.Etale.sq10c2ShriekFiniteLimits WeilConjectures.Etale.r2csShriekLimits WeilConjectures.Etale.r2csShriekColimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.openProperRestrictIso_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK
open WeilConjectures.Homological (exactRightBaseChangeIso_of_exact plusSquareIso plusSquareIso_single)
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (restrCartesianPushforwardIso)
open private WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma sq10c_chase {𝒞 : Type*} [Category* 𝒞] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ Z₀ Z₁ Z₂ : 𝒞}
    (o : X₀ ⟶ X₃) (b : X₀ ⟶ X₁) (a₁ : X₁ ⟶ X₂) (a₂ : X₂ ⟶ X₃) (ρ : X₃ ⟶ X₄) (d : X₄ ⟶ X₅) (s : X₅ ⟶ X₆)
    (rx : X₁ ⟶ X₇) (r₁ : X₇ ⟶ X₈) (r₂ : X₈ ⟶ X₄) (kx : X₀ ⟶ Z₀) (B' : Z₀ ⟶ X₇) (kr : Z₀ ⟶ Z₁)
    (kk : X₀ ⟶ Z₁) (sk : Z₁ ⟶ Z₂) (sy : Z₂ ⟶ X₆)
    (hR : o = b ≫ a₁ ≫ a₂) (hΦ : a₁ ≫ a₂ ≫ ρ = rx ≫ r₁ ≫ r₂) (hB : kx ≫ B' = b ≫ rx)
    (hF : B' ≫ r₁ ≫ r₂ ≫ d ≫ s = kr ≫ sk ≫ sy) (hK : kk = kx ≫ kr) :
    o ≫ ρ ≫ d ≫ s = kk ≫ sk ≫ sy := by
  subst hR hK
  simp only [Category.assoc]
  rw [reassoc_of% hΦ, ← reassoc_of% hB, hF]

set_option backward.isDefEq.respectTransparency.types false in

/-- The restriction of the derived open–proper exchange in degree zero -/
theorem _root_.solution {U M P Y Q : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i]
    (t : M ⟶ P) [IsOpenImmersion t] (r : M ⟶ Y) [IsFinite r] (p : P ⟶ Q) [IsFinite p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (H : IsPullback t r p k) (F : SmallEtaleAbelianSheaf U) :
    let SU := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf U) 0
    let SM := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf M) 0
    let SP := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0
    let SY := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf Y) 0
    let G := (shriek i).obj F
    let G' := (shriek (i ≫ t)).obj F
    let ur := (rightDerivedExactNatIso (smallEtalePushforward r)).hom.app (SM.obj G) ≫
      (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app G
    let up := (rightDerivedExactNatIso (smallEtalePushforward p)).hom.app (SP.obj G') ≫
      (exactPlusSingleNatIso (smallEtalePushforward p) 0).hom.app G'
    (OpenProperExchange.openProperRestrictIso t r p k H i).hom.app (SU.obj F) ≫
        (derivedPush r).map ((exactPlusSingleNatIso (shriek i) 0).hom.app F) ≫ ur =
      (pullPlus (restr k)).map ((derivedPush p).map ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).hom.app F) ≫ up) ≫
        (exactPlusSingleNatIso (restr k) 0).hom.app ((smallEtalePushforward p).obj G') ≫
        SY.map ((sq10Restrict i t r p k H).inv.app F ≫ (higherDirectImageZeroIso r).hom.app G) := by
  intro SU SM SP SY G G' ur up
  dsimp only [SU, SM, SP, SY, G, G', ur, up]
  let _ : (restr t).PreservesInjectiveObjects := ⟨fun {_} _ ↦ Injective.injective_of_adjoint (shriekAdj t) _⟩
  let _ : (smallEtalePushforward p).PreservesInjectiveObjects :=
    ⟨fun {I} _ ↦ WeilConjectures.TraceFormula.Proj.injective_pushforward p I⟩

  let β := restrCartesianPushforwardIso k p r t H.flip
  let x := (exactPlusSingleNatIso (shriek (i ≫ t)) 0).hom.app F
  let ψ := (restr t).map ((shriekCompIso i t).hom.app F) ≫ inv ((shriekAdj t).unit.app ((shriek i).obj F))

  have hR := lerayOpenRestrict_hom_app t r p k H i ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf U) 0).obj F)

  have hΦ : (pullPlus (restr t)).map
        ((WeilConjectures.PoincareDuality.TraceFK.pullPlusShriekComp i t).hom.app ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf U) 0).obj F)) ≫
      (openShriekUnitNatIso t).inv.app ((pullPlus (shriek i)).obj ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf U) 0).obj F)) ≫
      (exactPlusSingleNatIso (shriek i) 0).hom.app F =
      (pullPlus (restr t)).map x ≫ (exactPlusSingleNatIso (restr t) 0).hom.app ((shriek (i ≫ t)).obj F) ≫
        (DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf M) 0).map ψ := by
    have hS := pullPlusShriekComp_single i t F 0
    have hU := openShriekUnitNatIso_single t ((shriek i).obj F) 0
    have hN : (openShriekUnitNatIso t).inv.app ((pullPlus (shriek i)).obj
          ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf U) 0).obj F)) ≫
        (exactPlusSingleNatIso (shriek i) 0).hom.app F =
        (pullPlus (restr t)).map ((pullPlus (shriek t)).map ((exactPlusSingleNatIso (shriek i) 0).hom.app F)) ≫
          (openShriekUnitNatIso t).inv.app
            ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf M) 0).obj ((shriek i).obj F)) :=
      ((openShriekUnitNatIso t).inv.naturality ((exactPlusSingleNatIso (shriek i) 0).hom.app F)).symm
    have hE : (pullPlus (restr t)).map ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0).map
          ((shriekCompIso i t).hom.app F)) ≫
        (exactPlusSingleNatIso (restr t) 0).hom.app ((shriek t).obj ((shriek i).obj F)) =
        (exactPlusSingleNatIso (restr t) 0).hom.app ((shriek (i ≫ t)).obj F) ≫
          (DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf M) 0).map
            ((restr t).map ((shriekCompIso i t).hom.app F)) :=
      (exactPlusSingleNatIso (restr t) 0).hom.naturality ((shriekCompIso i t).hom.app F)
    rw [hN]
    have hU' : (openShriekUnitNatIso t).inv.app ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf M) 0).obj ((shriek i).obj F)) =
        (pullPlus (restr t)).map ((exactPlusSingleNatIso (shriek t) 0).hom.app ((shriek i).obj F)) ≫
          (exactPlusSingleNatIso (restr t) 0).hom.app ((shriek t).obj ((shriek i).obj F)) ≫
          (DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf M) 0).map (inv ((shriekAdj t).unit.app ((shriek i).obj F))) := by
      rw [← cancel_epi ((openShriekUnitNatIso t).hom.app ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf M) 0).obj ((shriek i).obj F))),
        Iso.hom_inv_id_app, reassoc_of% hU, ← CategoryTheory.Functor.map_comp, IsIso.hom_inv_id,
        CategoryTheory.Functor.map_id]
      rfl
    rw [hU', ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, hS, Functor.map_comp_assoc]
    dsimp only [x, ψ]
    rw [CategoryTheory.Functor.map_comp, reassoc_of% hE]

  have hsq : β.hom.app ((shriek (i ≫ t)).obj F) ≫ (smallEtalePushforward r).map ψ =
      (sq10Restrict i t r p k H).inv.app F ≫ (higherDirectImageZeroIso r).hom.app ((shriek i).obj F) := by
    dsimp only [sq10Restrict, β, ψ]
    simp

  have hBn : (pullPlus (restr k)).map ((derivedPush p).map x) ≫
      (derivedPushOpenBaseChangeNatIso t r p k H).hom.app
        ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0).obj ((shriek (i ≫ t)).obj F)) =
      (derivedPushOpenBaseChangeNatIso t r p k H).hom.app ((pullPlus (shriek (i ≫ t))).obj
        ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf U) 0).obj F)) ≫
        (derivedPush r).map ((pullPlus (restr t)).map x) :=
    (derivedPushOpenBaseChangeNatIso t r p k H).hom.naturality x
  have hDn := (rightDerivedExactNatIso (smallEtalePushforward r)).hom.naturality
    ((exactPlusSingleNatIso (restr t) 0).hom.app ((shriek (i ≫ t)).obj F) ≫
      (DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf M) 0).map ψ)
  have hC1 := congr_app (exactRightBaseChangeIso_of_exact β)
    ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0).obj ((shriek (i ≫ t)).obj F))
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at hC1
  have hC1' : (derivedPushOpenBaseChangeNatIso t r p k H).hom.app
        ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0).obj ((shriek (i ≫ t)).obj F)) ≫
      (rightDerivedExactNatIso (smallEtalePushforward r)).hom.app ((pullPlus (restr t)).obj
        ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0).obj ((shriek (i ≫ t)).obj F))) =
      (pullPlus (restr k)).map ((rightDerivedExactNatIso (smallEtalePushforward p)).hom.app
        ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0).obj ((shriek (i ≫ t)).obj F))) ≫
        (plusSquareIso β).hom.app
          ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0).obj ((shriek (i ≫ t)).obj F)) := by
    rw [← hC1, ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  have hEr : (pullPlus (smallEtalePushforward r)).map
        ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf M) 0).map ψ) ≫
      (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app ((shriek i).obj F) =
      (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app ((restr t).obj ((shriek (i ≫ t)).obj F)) ≫
        (DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf Y) 0).map ((smallEtalePushforward r).map ψ) :=
    (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.naturality ψ
  have hPS := plusSquareIso_single β 0 ((shriek (i ≫ t)).obj F)
  have hF4 : (derivedPushOpenBaseChangeNatIso t r p k H).hom.app
        ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0).obj ((shriek (i ≫ t)).obj F)) ≫
      (derivedPush r).map ((exactPlusSingleNatIso (restr t) 0).hom.app ((shriek (i ≫ t)).obj F)) ≫
      (derivedPush r).map ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf M) 0).map ψ) ≫
      (rightDerivedExactNatIso (smallEtalePushforward r)).hom.app
        ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf M) 0).obj ((shriek i).obj F)) ≫
      (exactPlusSingleNatIso (smallEtalePushforward r) 0).hom.app ((shriek i).obj F) =
      (pullPlus (restr k)).map ((rightDerivedExactNatIso (smallEtalePushforward p)).hom.app
          ((DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0).obj ((shriek (i ≫ t)).obj F)) ≫
          (exactPlusSingleNatIso (smallEtalePushforward p) 0).hom.app ((shriek (i ≫ t)).obj F)) ≫
        (exactPlusSingleNatIso (restr k) 0).hom.app ((smallEtalePushforward p).obj ((shriek (i ≫ t)).obj F)) ≫
        (DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf Y) 0).map
          ((sq10Restrict i t r p k H).inv.app F ≫ (higherDirectImageZeroIso r).hom.app ((shriek i).obj F)) := by
    rw [← Functor.map_comp_assoc (derivedPush r)]
    erw [reassoc_of% hDn, reassoc_of% hC1']
    rw [CategoryTheory.Functor.map_comp (pullPlus (smallEtalePushforward r)), Category.assoc, hEr,
      reassoc_of% hPS, ← hsq]
    simp only [CategoryTheory.Functor.map_comp, Category.assoc]

  have hΦ' := congrArg (derivedPush r).map hΦ
  simp only [CategoryTheory.Functor.map_comp] at hΦ'
  exact sq10c_chase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hR hΦ' hBn hF4 (CategoryTheory.Functor.map_comp _ _ _)

end WeilConjectures.Etale
end

end
