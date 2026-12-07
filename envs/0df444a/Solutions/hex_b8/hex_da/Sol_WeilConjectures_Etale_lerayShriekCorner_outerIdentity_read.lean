-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_outerIdentity_read
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T07:59:44.963487+00:00
-- url     : https://prove2.me/submissions/9c77150c-9a8e-456a-8d72-912b2715537c

import Mathlib
import Definitions.hex_f3.hex_af.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZeroHeavy
import Theorems.hex_98.hex_53.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelComplex_isLevel
import Theorems.hex_21.hex_1c.Thm_WeilConjectures_PoincareDuality_TraceFK_constantLevelShriek_isPrimary
import Theorems.hex_2a.hex_66.Thm_WeilConjectures_Etale_lerayLevelDiagram_comp_homology_single
import Theorems.hex_39.hex_ea.Thm_WeilConjectures_Etale_lerayLevelDiagram_comp_shriek
import Theorems.hex_0f.hex_09.Thm_WeilConjectures_Etale_lerayLevelDiagram_of_iso
import Theorems.hex_1a.hex_ba.Thm_WeilConjectures_Etale_lerayShriekCorner_assoc_firstTop
import Theorems.hex_ee.hex_0b.Thm_WeilConjectures_Etale_lerayShriekCorner_identity_degreeZero_read
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_outerIdentity_read`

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

open WeilConjectures.TraceFormula.Glue (locallyProjective_comp_closed locallyProjective_pullback_fst)
open private WeilConjectures.PoincareDuality.TraceFK.finiteShriekSingleIso from Definitions.hex_f3.hex_af.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZeroHeavy

local notation "Sp" => DerivedCategory.Plus.singleFunctor
local notation "Hp" => DerivedCategory.Plus.homologyFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma pco_tors_map {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] [Preadditive 𝒞] [Preadditive 𝒟]
    (F : 𝒞 ⥤ 𝒟) [F.Additive] {A : 𝒞} {n : ℕ} (h : n • 𝟙 A = 0) : n • 𝟙 (F.obj A) = 0 := by
  rw [← F.map_id, ← F.map_nsmul, h, F.map_zero]

private lemma pco_tors_iso {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] {A B : 𝒞} (e : A ≅ B) {n : ℕ}
    (h : n • 𝟙 B = 0) : n • 𝟙 A = 0 := by
  have h' : e.hom ≫ (n • 𝟙 B) ≫ e.inv = n • 𝟙 A := by
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Iso.hom_inv_id]
  rw [← h', h, Limits.zero_comp, Limits.comp_zero]

private theorem pco_fin {𝒞 : Type*} [Category* 𝒞] {a b c d : 𝒞} (p : a = b) (E : b ⟶ c) (θ : c ⟶ d)
    (R : a ⟶ d) (h : eqToHom p ≫ E ≫ θ = R) : E ≫ θ = eqToHom p.symm ≫ R := by
  subst p
  simpa using h

set_option backward.isDefEq.respectTransparency.types false in

private theorem pco_C0 {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {X Y P : Scheme.{0}} (w : Y ⟶ Spec (.of K)) (i : X ⟶ P) [IsOpenImmersion i] (r : P ⟶ Y) [IsProper r]
    {u : Y ⟶ Y} (hu : u = 𝟙 Y) (m : Model u) [IsFinite m.p] [IsClosedImmersion m.j]
    [LocallyOfFiniteType (r ≫ w)] [LocallyOfFiniteType (m.p ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y] [IsLocallyNoetherian Y]
    (hr : LocallyProjective K r) (hm : LocallyProjective K m.p) (h : i ≫ r = ((i ≫ r) ≫ m.j) ≫ m.p) (e : ℕ)
    (hd : ∀ s : Y, topologicalKrullDim ↥((m.j ≫ m.p).base ⁻¹' {s}) ≤ (0 : ℕ)) (hS : IsUnit (ℓ : Γ(Y, ⊤)))
    [∀ x, ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    (ν : ℕ) (hjp : m.j ≫ m.p = 𝟙 Y) (h₂ : m.j ≫ m.p = ((m.j ≫ m.p) ≫ m.j) ≫ m.p)
    (hp₀ : LocallyProjective K ((m.p ≫ m.j) ≫ m.p)) (hrk : LocallyProjective K (m.p ≫ m.j))
    (hG' : LerayLevelDiagram ((CurveTr.Dsh ℓ X ⋙ RfShriek.higher i r (2 * e)) ⋙
      Sp (SmallEtaleAbelianSheaf Y) 0))
    [iLm : ∀ x, ((lerayShriekAb m.j m.p).obj
      (((CurveTr.Dsh ℓ X ⋙ RfShriek.higher i r (2 * e)) ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (ht₂ : ∀ (x : ℕ) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb m.j m.p).obj
      (((CurveTr.Dsh ℓ X ⋙ RfShriek.higher i r (2 * e)) ⋙ Sp _ 0).obj x))) = 0) :
    ((haveI := IsProper.instOfIsFinite m.p
      lerayShriekCorner w m.j m.p m.j m.p m.j m.p hm hm hm h₂ 0 0 ℓ hd hS
        (CurveTr.Dsh ℓ X ⋙ RfShriek.higher i r (2 * e)) hG' ht₂).hom.app ν :
        (RfShriek.higher m.j m.p (2 * 0)).obj ((CurveTr.Dsh ℓ X ⋙ RfShriek.higher i r (2 * e)).obj ν) ⟶ _) =
      (RfShriek.higher m.j m.p (2 * 0)).map
        (eqToHom (by rw [Nat.zero_add]) ≫
          (lerayShriekCorner w i r m.j m.p i r hr hm hr h 0 e ℓ hd hS (CurveTr.Dsh ℓ X)
            (constantLevelComplex_isLevel ℓ X) (fun x b => constantLevelShriek_isPrimary ℓ i r x b)).hom.app ν) := by
  have hG := constantLevelComplex_isLevel ℓ X
  have ht₁ : ∀ (x : ℕ) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x))) = 0 :=
    fun x a => constantLevelShriek_isPrimary ℓ i r x a

  have hA := lerayShriekCorner_assoc_firstTop w i r i r m.j m.p m.j m.p m.j m.p i r hr hr hm hm hm hr
    h h₂ h h 0 e ℓ hd hd hd hS hS (CurveTr.Dsh ℓ X) hG hG' ht₁ ht₂ ht₁
  have hx := congrArg (fun t => t.app ν) hA
  simp only [NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.id_comp, Category.comp_id,
    eqToHom_app] at hx
  have hC := (cancel_epi _).1 hx

  have hw : m.j ≫ m.p ≫ w = w := by rw [← Category.assoc, hjp, Category.id_comp]
  have hEw : ∀ (w₀ : Y ⟶ Spec (.of K)) (_ : w₀ = w) [LocallyOfFiniteType (r ≫ w₀)]
      [LocallyOfFiniteType (m.p ≫ w₀)],
      lerayShriekCorner w₀ i r m.j m.p i r hr hm hr h 0 e ℓ hd hS (CurveTr.Dsh ℓ X) hG ht₁ =
        lerayShriekCorner w i r m.j m.p i r hr hm hr h 0 e ℓ hd hS (CurveTr.Dsh ℓ X) hG ht₁ := by
    rintro w₀ rfl _ _; rfl
  rw [hEw _ hw] at hC

  erw [Category.comp_id] at hC

  have hI : lerayShriekCorner w m.j m.p m.j m.p m.j m.p hm hm hm h₂ 0 0 ℓ hd hS
      (CurveTr.Dsh ℓ X ⋙ RfShriek.higher i r (2 * e)) hG' ht₂ =
      (haveI := IsProper.instOfIsFinite m.p
       lerayShriekCorner w m.j m.p m.j m.p m.j m.p hm hm hm h₂ 0 0 ℓ hd hS
        (CurveTr.Dsh ℓ X ⋙ RfShriek.higher i r (2 * e)) hG' ht₂) := rfl
  rw [hI] at hC
  exact hC

set_option backward.isDefEq.respectTransparency.types false in

/-- Reading of the Leray corner with a finite model of the identity as outer step -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (ℓ : ℕ) [Fact ℓ.Prime]
    {X Y P : Scheme.{0}} (w : Y ⟶ Spec (.of K)) (i : X ⟶ P) [IsOpenImmersion i] (r : P ⟶ Y) [IsProper r]
    {u : Y ⟶ Y} (hu : u = 𝟙 Y) (m : Model u) [IsFinite m.p] [IsClosedImmersion m.j]
    [LocallyOfFiniteType (r ≫ w)] [LocallyOfFiniteType (m.p ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace Y] [IsLocallyNoetherian Y]
    (hr : LocallyProjective K r) (hm : LocallyProjective K m.p) (h : i ≫ r = ((i ≫ r) ≫ m.j) ≫ m.p) (e : ℕ)
    (hd : ∀ s : Y, topologicalKrullDim ↥((m.j ≫ m.p).base ⁻¹' {s}) ≤ (0 : ℕ)) (hS : IsUnit (ℓ : Γ(Y, ⊤)))
    [∀ x, ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    (ν : ℕ) :
    (lerayShriekCorner w i r m.j m.p i r hr hm hr h 0 e ℓ hd hS (CurveTr.Dsh ℓ X)
        (constantLevelComplex_isLevel ℓ X) (fun x b => constantLevelShriek_isPrimary ℓ i r x b)).hom.app ν ≫
      (openFiniteModelZeroIso m.j m.p (2 * 0) rfl).hom.app ((RfShriek.higher i r (2 * e)).obj ((CurveTr.Dsh ℓ X).obj ν)) =
    eqToHom (by rw [Nat.zero_add]; rfl) ≫
      (smallEtalePushforwardId Y).inv.app ((RfShriek.higher i r (2 * e)).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      eqToHom (congrArg (fun f => (smallEtalePushforward f).obj
        ((RfShriek.higher i r (2 * e)).obj ((CurveTr.Dsh ℓ X).obj ν))) (m.fac.trans hu).symm) := by
  have hjp : m.j ≫ m.p = 𝟙 Y := m.fac.trans hu
  have h₂ : m.j ≫ m.p = ((m.j ≫ m.p) ≫ m.j) ≫ m.p := by rw [hjp, Category.id_comp, hjp]

  have hp₀ : LocallyProjective K ((m.p ≫ m.j) ≫ m.p) := by
    rw [Category.assoc, hjp, Category.comp_id]; exact hm
  have hrk : LocallyProjective K (m.p ≫ m.j) := by
    have hsnd : LocallyProjective K (pullback.snd m.p m.p) := by
      have e₀ := locallyProjective_comp_closed (pullbackSymmetry m.p m.p).hom
        (locallyProjective_pullback_fst m.p m.p w hm)
      simpa only [pullbackSymmetry_hom_comp_fst] using e₀
    let s := pullback.lift (𝟙 m.P) (m.p ≫ m.j) (f := m.p) (g := m.p)
      (by rw [Category.id_comp, Category.assoc, hjp, Category.comp_id])
    haveI : IsClosedImmersion (s ≫ pullback.fst m.p m.p) := by
      rw [show s ≫ pullback.fst m.p m.p = 𝟙 m.P from pullback.lift_fst _ _ _]; infer_instance
    haveI : IsClosedImmersion s := IsClosedImmersion.of_comp s (pullback.fst m.p m.p)
    have e₁ := locallyProjective_comp_closed s hsnd
    rwa [show s ≫ pullback.snd m.p m.p = m.p ≫ m.j from pullback.lift_snd _ _ _] at e₁

  have hG := constantLevelComplex_isLevel ℓ X
  have hG' : LerayLevelDiagram ((CurveTr.Dsh ℓ X ⋙ RfShriek.higher i r (2 * e)) ⋙
      Sp (SmallEtaleAbelianSheaf Y) 0) := by
    have h₀ := lerayLevelDiagram_comp_homology_single _ (lerayLevelDiagram_comp_shriek i r _ hG) ((2 * e : ℕ) : ℤ)
    exact lerayLevelDiagram_of_iso
      (Functor.isoWhiskerRight (Functor.isoWhiskerLeft (CurveTr.Dsh ℓ X) (shriekHigherNatIso i r (2 * e)))
        (Sp (SmallEtaleAbelianSheaf Y) 0)) h₀
  haveI iLm : ∀ x, ((lerayShriekAb m.j m.p).obj
      (((CurveTr.Dsh ℓ X ⋙ RfShriek.higher i r (2 * e)) ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => DerivedCategory.Plus.TStructure.t.isLE_of_iso (WeilConjectures.PoincareDuality.TraceFK.finiteShriekSingleIso m.j m.p _).symm 0
  have ht₁ : ∀ (x : ℕ) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ X ⋙ Sp _ 0).obj x))) = 0 :=
    fun x a => constantLevelShriek_isPrimary ℓ i r x a
  have ht₂ : ∀ (x : ℕ) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb m.j m.p).obj
      (((CurveTr.Dsh ℓ X ⋙ RfShriek.higher i r (2 * e)) ⋙ Sp _ 0).obj x))) = 0 := by
    intro x a
    obtain ⟨N, hN⟩ := constantLevelShriek_isPrimary ℓ i r x ((2 * e : ℕ) : ℤ)
    have hF : (ℓ ^ N) • 𝟙 ((RfShriek.higher i r (2 * e)).obj ((CurveTr.Dsh ℓ X).obj x)) = 0 :=
      pco_tors_iso ((shriekHigherNatIso i r (2 * e)).app _).symm hN
    exact ⟨N, pco_tors_iso ((Hp _ a).mapIso (WeilConjectures.PoincareDuality.TraceFK.finiteShriekSingleIso m.j m.p _))
      (pco_tors_map (shriek m.j ⋙ smallEtalePushforward m.p ⋙ Sp _ 0 ⋙ Hp _ a) hF)⟩
  have hC := pco_C0 ℓ w i r hu m hr hm h e hd hS ν hjp h₂ hp₀ hrk hG' ht₂
  have hk := lerayShriekCorner_identity_degreeZero_read w m.j m.p hm hrk hp₀ hjp h₂ ℓ hd hS
    (CurveTr.Dsh ℓ X ⋙ RfShriek.higher i r (2 * e)) hG' ht₂ ν _ hC
  rw [Category.assoc] at hk
  exact pco_fin _ _ _ _ hk

end WeilConjectures.Etale
end

end
