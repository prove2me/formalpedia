-- Prove2me | solution 1 for WeilConjectures.Etale.openExchange_degreeZero_core_diagram
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T14:19:43.330318+00:00
-- url     : https://prove2.me/submissions/eadf1966-3a14-420b-9fa9-332bc9c0e838

import Mathlib
import Definitions.hex_f7.hex_a4.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchangeHeavy
import Theorems.hex_02.hex_e2.Thm_WeilConjectures_Etale_concentratedRead_diagram
import Theorems.hex_b0.hex_d1.Thm_WeilConjectures_Etale_openProperRestrictIso_zero
import Theorems.hex_63.hex_29.Thm_WeilConjectures_Etale_openCounit_single

attribute [local instance] WeilConjectures.Etale.gsqrShriekLimits WeilConjectures.Etale.gsqShriekLimits WeilConjectures.Etale.sq10cShriekFiniteLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.openExchange_degreeZero_core_diagram`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
open private WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction from Definitions.hex_fe.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenAdj
open private WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict from Definitions.hex_fb.hex_73.Def_WeilConjectures_PoincareDuality_TraceFKLerayOpenExchange

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Abstrait

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  {L : A ⥤ B} {R : B ⥤ A} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]

end Abstrait

private lemma solve6 {𝒞 : Type*} [Category* 𝒞] {A B C D E : 𝒞} (o : A ⟶ B) (oinv : B ⟶ A) (φ : B ⟶ C)
    (Rbu : A ⟶ D) (eR : D ⟶ E) (s₁ : E ⟶ C) (s₂ : C ⟶ E) (ho : oinv ≫ o = 𝟙 _) (hs : s₁ ≫ s₂ = 𝟙 _)
    (h : o ≫ φ = Rbu ≫ eR ≫ s₁) : oinv ≫ Rbu ≫ eR = φ ≫ s₂ := by
  rw [← Category.comp_id eR, ← hs, ← reassoc_of% h, reassoc_of% ho]

private lemma chaseMain {𝒞 : Type*} [Category* 𝒞]
    {P₀ P₁ P₂ P₃ P₄ P₆ P₇ P₈ P₉ P₁₀ P₁₁ P₁₂ : 𝒞}
    (a : P₀ ⟶ P₁) (ci : P₁ ⟶ P₂) (ch : P₂ ⟶ P₁) (b : P₁ ⟶ P₀) (u : P₀ ⟶ P₃) (cdi : P₂ ⟶ P₄)
    (Sw : P₄ ⟶ P₃) (Sw1 : P₄ ⟶ P₁₂) (Sw2 : P₁₂ ⟶ P₃) (kl : P₂ ⟶ P₆) (εX : P₆ ⟶ P₁)
    (KRbu : P₆ ⟶ P₇) (εZ : P₇ ⟶ P₃) (KeR : P₇ ⟶ P₈) (eK : P₈ ⟶ P₉) (Sε : P₉ ⟶ P₃)
    (KoRe : P₂ ⟶ P₈) (KφS : P₂ ⟶ P₈) (Kφ : P₂ ⟶ P₁₀) (KS' : P₁₀ ⟶ P₈) (eKr : P₁₀ ⟶ P₁₁)
    (Skg : P₁₁ ⟶ P₉) (Skz : P₁₁ ⟶ P₁₂) (Sks : P₁₂ ⟶ P₉) (Sw2' : P₁₂ ⟶ P₃)
    (hSw : Sw = Sw1 ≫ Sw2) (m1 : ch = kl ≫ εX) (m2 : ci ≫ ch = 𝟙 _) (m3 : a ≫ b = 𝟙 _)
    (m4 : KRbu ≫ εZ = εX ≫ b ≫ u) (m5 : εZ = KeR ≫ eK ≫ Sε)
    (hs1 : KoRe = kl ≫ KRbu ≫ KeR) (hs2 : KφS = Kφ ≫ KS') (h6 : KoRe = KφS)
    (m7 : cdi ≫ Sw1 = Kφ ≫ eKr ≫ Skz) (m8 : Sw2 = Sw2') (hs4 : Sw2' = Sks ≫ Sε)
    (m9 : KS' ≫ eK = eKr ≫ Skg) (hs3 : Skg = Skz ≫ Sks) :
    a ≫ ci ≫ cdi ≫ Sw = u := by
  have hT : cdi ≫ Sw = ch ≫ b ≫ u := by
    rw [hSw, m8, hs4, reassoc_of% m7, ← reassoc_of% hs3, ← reassoc_of% m9, ← reassoc_of% hs2, ← h6, hs1, m1]
    simp only [Category.assoc]
    rw [← m4, m5]
  rw [hT, reassoc_of% m2, reassoc_of% m3]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- The open exchange in degree zero read through the exact comparisons -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {U M P Y Q : Scheme.{0}} (i : U ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t]
    (r : M ⟶ Y) [IsFinite r] (p : P ⟶ Q) [IsFinite p] (hpP : LocallyProjective K p)
    (k : Y ⟶ Q) [IsOpenImmersion k] (H : IsPullback t r p k) {D : Type*} [Category* D]
    (G : D ⥤ SmallEtaleAbelianSheaf U) (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf U) 0)) (ν : D) :
    let E' := (G ⋙ Sp (SmallEtaleAbelianSheaf U) 0) ⋙ lerayShriekAb i r
    let L := E' ⋙ pullPlus (shriek k)
    letI : ∀ ν : D, (L.obj ν).IsLE 0 := fun y => finiteLerayInput_isLE i r k (G.obj y)
    letI : ∀ ν : D, (L.obj ν).IsGE 0 := fun y => finiteLerayInput_isGE i r k (G.obj y)
    let Λ := G.obj ν
    let F := (shriek (i ≫ t)).obj Λ
    (derivedPush p).map ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).inv.app Λ) ≫
      (lerayOpenExchangeNatIso t r p hpP k H i (G ⋙ Sp (SmallEtaleAbelianSheaf U) 0)
        hG).inv.app ν ≫
      (concentratedDiagramIso L 0).hom.app ν ≫
      (Sp (SmallEtaleAbelianSheaf Q) 0).map ((exactPlusHomologyNatIso (shriek k) 0).hom.app (E'.obj ν) ≫
        (shriek k).map ((shriekHigherNatIso i r (2 * 0)).hom.app Λ) ≫ (sq10Exchange i t r p k H).app Λ) =
    (rightDerivedExactNatIso (smallEtalePushforward p)).hom.app ((Sp _ 0).obj F) ≫
      (exactPlusSingleNatIso (smallEtalePushforward p) 0).hom.app F := by

  dsimp only
  have hch : (lerayOpenExchangeNatIso t r p hpP k H i (G ⋙ Sp (SmallEtaleAbelianSheaf U) 0)
      hG).hom.app ν =
      (pullPlus (shriek k)).map ((WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict t r p k H i).inv.app
        ((Sp _ 0).obj (G.obj ν))) ≫
      (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction k).counit.app
        ((lerayShriekAb (i ≫ t) p).obj ((Sp _ 0).obj (G.obj ν))) := by
    simp [lerayOpenExchangeNatIso, openShriekCounitNatIso]
  have m2 := (lerayOpenExchangeNatIso t r p hpP k H i (G ⋙ Sp (SmallEtaleAbelianSheaf U) 0) hG).inv_hom_id_app ν
  have m3 : (derivedPush p).map ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).inv.app (G.obj ν)) ≫ ((derivedPush p).map ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).hom.app (G.obj ν))) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  have m4 := (WeilConjectures.PoincareDuality.TraceFK.openShriekAdjunction k).counit.naturality (((derivedPush p).map ((exactPlusSingleNatIso (shriek (i ≫ t)) 0).hom.app (G.obj ν))) ≫ ((rightDerivedExactNatIso (smallEtalePushforward p)).hom.app ((Sp _ 0).obj ((shriek (i ≫ t)).obj (G.obj ν))) ≫
    (exactPlusSingleNatIso (smallEtalePushforward p) 0).hom.app ((shriek (i ≫ t)).obj (G.obj ν))))
  simp only [Functor.comp_map, Functor.id_map] at m4
  have m5 := WeilConjectures.Etale.openCounit_single k ((smallEtalePushforward p).obj ((shriek (i ≫ t)).obj (G.obj ν)))
  have hc0 := openProperRestrictIso_zero i t r p k H (G.obj ν)
  have hs : (Sp (SmallEtaleAbelianSheaf Y) 0).map ((sq10Restrict i t r p k H).inv.app (G.obj ν) ≫
        (higherDirectImageZeroIso r).hom.app ((shriek i).obj (G.obj ν))) ≫
      (Sp (SmallEtaleAbelianSheaf Y) 0).map ((higherDirectImageZeroIso r).inv.app ((shriek i).obj (G.obj ν)) ≫
        (sq10Restrict i t r p k H).hom.app (G.obj ν)) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp]; simp
  have ho : (WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict t r p k H i).inv.app ((Sp _ 0).obj (G.obj ν)) ≫
      (WeilConjectures.PoincareDuality.TraceFK.lerayOpenRestrict t r p k H i).hom.app ((Sp _ 0).obj (G.obj ν)) = 𝟙 _ :=
    Iso.inv_hom_id_app _ _
  have h6 := congrArg (pullPlus (shriek k)).map (solve6 _ _ _ _ _ _ _ ho hs hc0)
  have m7 := concentratedRead_diagram i r k G ν
  have m8 : (Sp (SmallEtaleAbelianSheaf Q) 0).map ((sq10Exchange i t r p k H).app (G.obj ν)) =
      (Sp (SmallEtaleAbelianSheaf Q) 0).map ((shriek k).map ((sq10Restrict i t r p k H).hom.app (G.obj ν)) ≫
        (shriekAdj k).counit.app ((smallEtalePushforward p).obj ((shriek (i ≫ t)).obj (G.obj ν)))) := by
    congr 1
  have m9 := (exactPlusSingleNatIso (shriek k) 0).hom.naturality
    ((higherDirectImageZeroIso r).inv.app ((shriek i).obj (G.obj ν)) ≫ (sq10Restrict i t r p k H).hom.app (G.obj ν))
  simp only [Functor.comp_map] at m9
  exact chaseMain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    ((congrArg _ (Category.assoc _ _ _).symm).trans (CategoryTheory.Functor.map_comp _ _ _)) hch m2 m3 m4 m5
    ((CategoryTheory.Functor.map_comp _ _ _).trans (congrArg _ (CategoryTheory.Functor.map_comp _ _ _)))
    (CategoryTheory.Functor.map_comp _ _ _) h6 m7 m8 (CategoryTheory.Functor.map_comp _ _ _) m9
    ((congrArg _ (CategoryTheory.Functor.map_comp _ _ _)).trans (CategoryTheory.Functor.map_comp _ _ _))

end WeilConjectures.Etale
end

end
