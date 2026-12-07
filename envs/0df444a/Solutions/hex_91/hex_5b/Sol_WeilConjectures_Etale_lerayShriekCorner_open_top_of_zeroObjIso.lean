-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_open_top_of_zeroObjIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T12:05:33.053566+00:00
-- url     : https://prove2.me/submissions/b869a2b0-0509-4de7-bdbe-6d1736741b6d

import Mathlib
import Definitions.hex_76.hex_c1.Def_WeilConjectures_Etale_LerayShriekCornerOpenTopDefs
import Definitions.hex_db.hex_42.Def_WeilConjectures_Etale_RfShriekObjIso
import Theorems.hex_37.hex_cb.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_crossNatural
import Theorems.hex_75.hex_1d.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_single
import Theorems.hex_41.hex_5d.Thm_WeilConjectures_Etale_shriekHigherNatIso_id_zero_app

attribute [local instance] WeilConjectures.Etale.r2cMainShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_open_top_of_zeroObjIso`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayShriekTopReadNatIso exactPlusSingleNatIso shriekHigherNatIso derivedShriekHigher)

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem lerayShriekCorner_open_top_old {K : Type} [Field K] [PerfectField K] {X Y S Q : Scheme.{0}}
    (ι : X ⟶ Y) [IsOpenImmersion ι] (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [IsLocallyNoetherian S] (hq : LocallyProjective K q) (ℓ : ℕ)
    (d : ℕ) (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    [∀ x, (((G ⋙ Sp _ 0) ⋙ lerayShriekAb ι (𝟙 Y)).obj x).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb ι (𝟙 Y)).obj ((G ⋙ Sp _ 0).obj x))) = 0) (x : D) {Z : SmallEtaleAbelianSheaf S}
    (u : (derivedShriekHigher k q ((2 * d : ℕ) : ℤ)).obj ((RfShriek.higher ι (𝟙 Y) (2 * 0)).obj (G.obj x)) ⟶ Z) :
    (lerayShriekTopReadNatIso k q hq d ℓ hd hS ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb ι (𝟙 Y))
        (2 * 0) ht).hom.app x ≫
      (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map
        ((exactPlusSingleNatIso (shriek k) 0).inv.app ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj
          ((lerayShriekAb ι (𝟙 Y)).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)))) ≫
      (derivedShriekHigher k q ((2 * d : ℕ) : ℤ)).map ((shriekHigherNatIso ι (𝟙 Y) (2 * 0)).hom.app (G.obj x)) ≫ u =
    (Hp (SmallEtaleAbelianSheaf S) (((2 * 0 : ℕ) : ℤ) + 2 * (d : ℤ))).map ((lerayShriekAb k q).map (r2cFI ι G x).hom) ≫
      (Hp (SmallEtaleAbelianSheaf S) (((0 : ℕ) : ℤ) + 2 * (d : ℤ))).map ((derivedPush q).map
        ((exactPlusSingleNatIso (shriek k) ((0 : ℕ) : ℤ)).hom.app ((G ⋙ shriek ι).obj x) ≫
          (Sp (SmallEtaleAbelianSheaf Q) ((0 : ℕ) : ℤ)).map ((shriek k).map
            ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).inv.app ((G ⋙ shriek ι).obj x))))) ≫
      eqToHom (congrArg (fun n => (Hp (SmallEtaleAbelianSheaf S) n).obj _)
        (by simp : ((0 : ℕ) : ℤ) + 2 * (d : ℤ) = 2 * (d : ℤ))) ≫
      (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map
        ((exactPlusSingleNatIso (shriek k) 0).inv.app ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj
          ((r2cF₂ ι G).obj x))) ≫
      (derivedShriekHigher k q ((2 * d : ℕ) : ℤ)).map
        ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app ((shriek ι).obj (G.obj x))) ≫
      (derivedShriekHigher k q ((2 * d : ℕ) : ℤ)).map
        ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj (G.obj x))) ≫ u := by

  haveI i1 : ∀ x, ((r2cF₂ ι G).obj x).IsLE ((2 * 0 : ℕ) : ℤ) := fun x =>
    inferInstanceAs (((Sp (SmallEtaleAbelianSheaf Y) ((0 : ℕ) : ℤ)).obj ((shriek ι).obj (G.obj x))).IsLE ((0 : ℕ) : ℤ))
  haveI i2 : ∀ x, (((r2cF₂ ι G) ⋙ pullPlus (shriek k)).obj x).IsLE ((2 * 0 : ℕ) : ℤ) := fun x => by
    haveI : ((shriek k ⋙ Sp (SmallEtaleAbelianSheaf Q) ((0 : ℕ) : ℤ)).obj ((shriek ι).obj (G.obj x))).IsLE
        ((2 * 0 : ℕ) : ℤ) :=
      inferInstanceAs (((Sp (SmallEtaleAbelianSheaf Q) ((0 : ℕ) : ℤ)).obj
        ((shriek k).obj ((shriek ι).obj (G.obj x)))).IsLE ((0 : ℕ) : ℤ))
    exact DerivedCategory.Plus.TStructure.t.isLE_of_iso
      ((exactPlusSingleNatIso (shriek k) ((0 : ℕ) : ℤ)).app ((shriek ι).obj (G.obj x))).symm _
  haveI i0 : ∀ x, ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb ι (𝟙 Y))).obj x).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => inferInstance
  haveI i3 : ∀ x, ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb ι (𝟙 Y)) ⋙ pullPlus (shriek k)).obj x).IsLE ((2 * 0 : ℕ) : ℤ) := fun x => by
    haveI : ((pullPlus (shriek k)).obj ((r2cF₂ ι G).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) := i2 x
    exact DerivedCategory.Plus.TStructure.t.isLE_of_iso ((pullPlus (shriek k)).mapIso (r2cFI ι G x)).symm _
  have h₂ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((r2cF₂ ι G).obj x)) = 0 := by
    intro x a
    obtain ⟨N, hN⟩ := ht x a
    refine ⟨N, ?_⟩
    let e := (Hp (SmallEtaleAbelianSheaf Y) a).mapIso (r2cFI ι G x)
    have : (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((r2cF₂ ι G).obj x)) = e.inv ≫ ((ℓ ^ N) • 𝟙 ((Hp _ a).obj (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb ι (𝟙 Y)).obj x))) ≫ e.hom := by
      simp only [Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.id_comp, Iso.inv_hom_id]
    rw [this]
    erw [hN]
    simp
  have N := lerayShriekTopReadNatIso_crossNatural k q hq d ℓ hd hS ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb ι (𝟙 Y)) (r2cF₂ ι G) (2 * 0) ht h₂ x x (r2cFI ι G x).hom
  have hz : (shriekHigherNatIso ι (𝟙 Y) (2 * 0)).hom.app (G.obj x) =
      (Hp (SmallEtaleAbelianSheaf Y) ((0 : ℕ) : ℤ)).map (r2cFI ι G x).hom ≫
        (sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app ((shriek ι).obj (G.obj x)) ≫
        (higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj (G.obj x)) := by
    have z := shriekHigherNatIso_id_zero_app ι (G.obj x)
    refine (cancel_mono ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).hom.app
      ((shriek ι).obj (G.obj x)))).1 ?_
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    exact z
  rw [hz, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  have hε := congrArg (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map
    ((exactPlusSingleNatIso (shriek k) 0).inv.naturality ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).map (r2cFI ι G x).hom))
  have hε' : (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map
        ((exactPlusSingleNatIso (shriek k) 0).inv.app ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj
          ((lerayShriekAb ι (𝟙 Y)).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)))) ≫
      (derivedShriekHigher k q ((2 * d : ℕ) : ℤ)).map ((Hp (SmallEtaleAbelianSheaf Y) ((0 : ℕ) : ℤ)).map (r2cFI ι G x).hom) =
      (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map
        ((shriek k ⋙ Sp (SmallEtaleAbelianSheaf Q) 0).map ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).map (r2cFI ι G x).hom)) ≫
      (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map
        ((exactPlusSingleNatIso (shriek k) 0).inv.app ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj ((r2cF₂ ι G).obj x))) := by
    simp only [Functor.map_comp] at hε
    exact hε.symm
  have hε'' := fun {Z : SmallEtaleAbelianSheaf S} (u : _ ⟶ Z) =>
    (Category.assoc _ _ u).symm.trans ((congrArg (· ≫ u) hε').trans (Category.assoc _ _ u))
  rw [hε'']
  have N' : (lerayShriekTopReadNatIso k q hq d ℓ hd hS ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb ι (𝟙 Y))
        (2 * 0) ht).hom.app x ≫
      (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map
        ((shriek k ⋙ Sp (SmallEtaleAbelianSheaf Q) 0).map ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).map (r2cFI ι G x).hom)) =
      (Hp (SmallEtaleAbelianSheaf S) (((2 * 0 : ℕ) : ℤ) + 2 * (d : ℤ))).map ((lerayShriekAb k q).map (r2cFI ι G x).hom) ≫
        (lerayShriekTopReadNatIso k q hq d ℓ hd hS (r2cF₂ ι G) (2 * 0) h₂).hom.app x := N
  have N'' := fun {Z : SmallEtaleAbelianSheaf S} (u : _ ⟶ Z) =>
    (Category.assoc _ _ u).symm.trans ((congrArg (· ≫ u) N').trans (Category.assoc _ _ u))
  rw [N'']
  haveI j1 : ∀ x, (((G ⋙ shriek ι) ⋙ Sp (SmallEtaleAbelianSheaf Y) ((0 : ℕ) : ℤ)).obj x).IsLE ((0 : ℕ) : ℤ) := i1
  haveI j2 : ∀ x, ((((G ⋙ shriek ι) ⋙ Sp (SmallEtaleAbelianSheaf Y) ((0 : ℕ) : ℤ)) ⋙ pullPlus (shriek k)).obj x).IsLE
      ((0 : ℕ) : ℤ) := i2
  have TS := lerayShriekTopReadNatIso_single k q hq d ℓ hd hS (G ⋙ shriek ι) h₂ x
  have e2 : (lerayShriekTopReadNatIso k q hq d ℓ hd hS (r2cF₂ ι G) (2 * 0) h₂).hom.app x =
      (lerayShriekTopReadNatIso k q hq d ℓ hd hS ((G ⋙ shriek ι) ⋙ Sp (SmallEtaleAbelianSheaf Y) ((0 : ℕ) : ℤ))
        0 h₂).hom.app x := rfl
  rw [e2, TS]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

/-- Reading of the top-degree Leray edge in degree $(d,0)$ for an open first step with identity compactification -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X Y S Q : Scheme.{0}}
    (ι : X ⟶ Y) [IsOpenImmersion ι] (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [IsLocallyNoetherian S] (hq : LocallyProjective K q) (ℓ : ℕ)
    (d : ℕ) (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    [∀ x, (((G ⋙ Sp _ 0) ⋙ lerayShriekAb ι (𝟙 Y)).obj x).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb ι (𝟙 Y)).obj ((G ⋙ Sp _ 0).obj x))) = 0) (x : D) {Z : SmallEtaleAbelianSheaf S}
    (u : (derivedShriekHigher k q ((2 * d : ℕ) : ℤ)).obj ((RfShriek.higher ι (𝟙 Y) (2 * 0)).obj (G.obj x)) ⟶ Z) :
    (lerayShriekTopReadNatIso k q hq d ℓ hd hS ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb ι (𝟙 Y))
        (2 * 0) ht).hom.app x ≫
      (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map
        ((exactPlusSingleNatIso (shriek k) 0).inv.app ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj
          ((lerayShriekAb ι (𝟙 Y)).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)))) ≫
      (derivedShriekHigher k q ((2 * d : ℕ) : ℤ)).map ((shriekHigherNatIso ι (𝟙 Y) (2 * 0)).hom.app (G.obj x)) ≫ u =
    (Hp (SmallEtaleAbelianSheaf S) (((2 * 0 : ℕ) : ℤ) + 2 * (d : ℤ))).map ((lerayShriekAb k q).map (r2cFI ι G x).hom) ≫
      (Hp (SmallEtaleAbelianSheaf S) (((0 : ℕ) : ℤ) + 2 * (d : ℤ))).map ((derivedPush q).map
        ((exactPlusSingleNatIso (shriek k) ((0 : ℕ) : ℤ)).hom.app ((G ⋙ shriek ι).obj x) ≫
          (Sp (SmallEtaleAbelianSheaf Q) ((0 : ℕ) : ℤ)).map ((shriek k).map
            ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).inv.app ((G ⋙ shriek ι).obj x))))) ≫
      eqToHom (congrArg (fun n => (Hp (SmallEtaleAbelianSheaf S) n).obj _)
        (by simp : ((0 : ℕ) : ℤ) + 2 * (d : ℤ) = 2 * (d : ℤ))) ≫
      (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map
        ((exactPlusSingleNatIso (shriek k) 0).inv.app ((Hp (SmallEtaleAbelianSheaf Y) ((2 * 0 : ℕ) : ℤ)).obj
          ((r2cF₂ ι G).obj x))) ≫
      (derivedShriekHigher k q ((2 * d : ℕ) : ℤ)).map
        ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf Y)).hom.app ((shriek ι).obj (G.obj x))) ≫
      (derivedShriekHigher k q ((2 * d : ℕ) : ℤ)).map
        ((higherDirectImageZeroIso (𝟙 Y) ≪≫ smallEtalePushforwardId Y).inv.app ((shriek ι).obj (G.obj x))) ≫
      (derivedShriekHigher k q ((2 * d : ℕ) : ℤ)).map (rfShriekZeroObjIso ι (G.obj x)).inv ≫ u := by
  have H := lerayShriekCorner_open_top_old ι k q hq ℓ d hd hS G ht x u
  rw [show (rfShriekZeroObjIso ι (G.obj x)).inv = 𝟙 _ from rfl, CategoryTheory.Functor.map_id, Category.id_comp]
  exact H

end WeilConjectures.Etale
end

end
