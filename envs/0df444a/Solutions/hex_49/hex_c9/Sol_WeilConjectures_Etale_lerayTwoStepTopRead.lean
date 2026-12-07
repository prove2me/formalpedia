-- Prove2me | solution 1 for WeilConjectures.Etale.lerayTwoStepTopRead
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:46:22.706534+00:00
-- url     : https://prove2.me/submissions/450922b6-8765-4216-92d5-f18319de23b7

import Mathlib
import Definitions.hex_60.hex_86.Def_WeilConjectures_Etale_LerayTwoStepTopReadDefs
import Theorems.hex_6d.hex_e7.Thm_WeilConjectures_Etale_lerayProjectiveEdgeNatIso_crossNat
import Theorems.hex_37.hex_cb.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_crossNatural
import Theorems.hex_75.hex_1d.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_single
import Theorems.hex_ce.hex_79.Thm_WeilConjectures_Homological_topKappa_homology

attribute [local instance] WeilConjectures.Etale.tShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayTwoStepTopRead`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso topTruncationNatIso lerayShriekAb lerayShriekTopReadNatIso LerayLevelDiagram lerayProjectiveEdgeNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma hp_index {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] {n m : ℤ} (hnm : n = m)
    {A B : DerivedCategory.Plus 𝒜} (f : A ⟶ B) :
    (Hp 𝒜 m).map f = eqToHom (by rw [hnm]) ≫ (Hp 𝒜 n).map f ≫ eqToHom (by rw [hnm]) := by
  subst hnm
  simp

private theorem two_abs {𝒴 𝒮 : Type*} [Category* 𝒴] [Category* 𝒮] (C1 : 𝒴 ⥤ 𝒮)
    {y₂ y₂' y₀ y₀' y₁ y₁' : 𝒴} {a₀ b₀ z₀ z₁ q₁ z₀' z₁' : 𝒮}
    (ed : a₀ ⟶ C1.obj y₂) (ed0 : b₀ ⟶ C1.obj y₂') (cs : a₀ ⟶ b₀)
    (hirE : y₂ ⟶ y₂') (hir : y₀ ⟶ y₀') (eY : y₂ = y₀) (eY' : y₂' = y₀')
    (hhir : hirE = eqToHom eY ≫ hir ≫ eqToHom eY'.symm)
    (tri : y₀ ⟶ y₁) (tri0 : y₀' ⟶ y₁') (s1 : y₁ ⟶ y₁') (s1i : y₁' ⟶ y₁) (hs1 : s1 ≫ s1i = 𝟙 _)
    (N2 : tri ≫ s1 = hir ≫ tri0) (N1 : ed ≫ C1.map hirE = cs ≫ ed0)
    (trj : z₀ ⟶ z₁) (P : z₁ ⟶ q₁) (hj : z₀ ⟶ z₀') (trj0 : z₀' ⟶ z₁') [Mono trj0] (sj : z₁ ⟶ z₁')
    (eA : a₀ = z₀) (eC : z₀' = b₀) (eR : q₁ = z₀') (eB : q₁ = b₀)
    (hcs : cs = eqToHom eA ≫ hj ≫ eqToHom eC) (R : sj = P ≫ eqToHom eR ≫ trj0)
    (N3 : trj ≫ sj = hj ≫ trj0) :
    ed ≫ C1.map (eqToHom eY ≫ tri) =
      eqToHom eA ≫ trj ≫ P ≫ eqToHom eB ≫ ed0 ≫ C1.map (eqToHom eY' ≫ tri0 ≫ s1i) := by
  have htri : tri = hir ≫ tri0 ≫ s1i := by
    rw [← reassoc_of% N2, hs1, Category.comp_id]
  have hhj : hj = trj ≫ P ≫ eqToHom eR := by
    rw [← cancel_mono trj0, Category.assoc, Category.assoc, ← R, N3]
  subst htri hhj hhir hcs
  subst eY eY' eA eC
  have N1' := N1
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc] at N1' ⊢
  rw [reassoc_of% N1']

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- Two-step reading of the top degree of a composite -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S] [IsLocallyNoetherian Y]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (d e ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (hdj : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ (e + d : ℕ))
    (he : ∀ y : Y, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ e)
    (hY : IsUnit (ℓ : Γ(Y, ⊤))) (hS : IsUnit (ℓ : Γ(S, ⊤))) {D : Type*} [Category* D]
    (L : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hL : LerayLevelDiagram L)
    (hL₀ : LerayLevelDiagram (L ⋙ Hp _ ((0 : ℕ) : ℤ) ⋙ Sp _ ((0 : ℕ) : ℤ)))
    [∀ x, (L.obj x).IsLE ((0 : ℕ) : ℤ)] [∀ x, ((L ⋙ pullPlus (shriek i)).obj x).IsLE ((0 : ℕ) : ℤ)]
    [∀ x, ((L ⋙ pullPlus (shriek j)).obj x).IsLE ((0 : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb i r).obj (L.obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    [∀ x, ((L ⋙ Hp _ ((0 : ℕ) : ℤ) ⋙ Sp _ ((0 : ℕ) : ℤ)).obj x).IsLE ((0 : ℕ) : ℤ)]
    [∀ x, (((L ⋙ Hp _ ((0 : ℕ) : ℤ) ⋙ Sp _ ((0 : ℕ) : ℤ)) ⋙ pullPlus (shriek i)).obj x).IsLE ((0 : ℕ) : ℤ)]
    [∀ x, (((L ⋙ Hp _ ((0 : ℕ) : ℤ) ⋙ Sp _ ((0 : ℕ) : ℤ)) ⋙ pullPlus (shriek j)).obj x).IsLE ((0 : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb i r).obj ((L ⋙ Hp _ ((0 : ℕ) : ℤ) ⋙ Sp _ ((0 : ℕ) : ℤ)).obj x)).IsLE
      ((2 * e : ℕ) : ℤ)]
    (t₁ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj (L.obj x)) = 0)
    (t₂ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i r).obj (L.obj x))) = 0)
    (t₃ : ∀ (x : D) (a : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((L ⋙ Hp _ ((0 : ℕ) : ℤ) ⋙ Sp _ ((0 : ℕ) : ℤ)).obj x)) = 0)
    (t₄ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i r).obj ((L ⋙ Hp _ ((0 : ℕ) : ℤ) ⋙ Sp _ ((0 : ℕ) : ℤ)).obj x))) = 0)
    (x : D) :
    (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (2 * e) ℓ hd hS L hL t₂).hom.app x ≫
        (shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp _ (2 * (d : ℤ))).map
          (eqToHom (by simp) ≫ (lerayShriekTopReadNatIso i r hr e ℓ he hY L 0 t₁).hom.app x) =
      eqToHom (by simp [mul_add]) ≫ (lerayShriekTopReadNatIso j p hp (e + d) ℓ hdj hS L 0 t₁).hom.app x ≫
        (Hp _ (2 * ((e + d : ℕ) : ℤ))).map ((derivedPush p).map
          ((exactPlusSingleNatIso (shriek j) ((0 : ℕ) : ℤ)).inv.app ((Hp _ ((0 : ℕ) : ℤ)).obj (L.obj x)))) ≫
        eqToHom (by simp [mul_add]; rfl) ≫
        (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (2 * e) ℓ hd hS
          (L ⋙ Hp _ ((0 : ℕ) : ℤ) ⋙ Sp _ ((0 : ℕ) : ℤ)) hL₀ t₄).hom.app x ≫
        (shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp _ (2 * (d : ℤ))).map
          (eqToHom (by simp [mul_add]) ≫
            (lerayShriekTopReadNatIso i r hr e ℓ he hY (L ⋙ Hp _ ((0 : ℕ) : ℤ) ⋙ Sp _ ((0 : ℕ) : ℤ)) 0 t₃).hom.app x ≫
            (Hp _ (2 * (e : ℤ))).map ((derivedPush r).map ((Sp _ 0).map ((shriek i).map
              ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).hom.app ((Hp _ ((0 : ℕ) : ℤ)).obj (L.obj x))))))) := by
  let L₀ := L ⋙ Hp _ ((0 : ℕ) : ℤ) ⋙ Sp _ ((0 : ℕ) : ℤ)
  let κ : L.obj x ⟶ L₀.obj x := (DerivedCategory.Plus.TStructure.t.truncGEπ ((0 : ℕ) : ℤ)).app (L.obj x) ≫
    (topTruncationNatIso L ((0 : ℕ) : ℤ)).hom.app x
  have kh := topKappa_homology L ((0 : ℕ) : ℤ) x
  have hk0 : (Hp _ ((0 : ℕ) : ℤ)).map κ =
      (sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).inv.app ((Hp _ ((0 : ℕ) : ℤ)).obj (L.obj x)) := by
    rw [← cancel_mono ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).hom.app _), Iso.inv_hom_id_app]
    exact kh
  have N1 := lerayProjectiveEdgeNatIso_crossNat w j p k q i r hp hq hr h d (2 * e) ℓ hd hS L hL L₀ hL₀ t₂ t₄ κ
  have N2 := lerayShriekTopReadNatIso_crossNatural i r hr e ℓ he hY L L₀ 0 t₁ t₃ x x κ
  have N3 := lerayShriekTopReadNatIso_crossNatural j p hp (e + d) ℓ hdj hS L L₀ 0 t₁ t₃ x x κ
  haveI : ∀ x, (((L ⋙ Hp _ ((0 : ℕ) : ℤ)) ⋙ Sp _ ((0 : ℕ) : ℤ)).obj x).IsLE ((0 : ℕ) : ℤ) :=
    fun x ↦ inferInstanceAs ((L₀.obj x).IsLE _)
  haveI : ∀ x, ((((L ⋙ Hp _ ((0 : ℕ) : ℤ)) ⋙ Sp _ ((0 : ℕ) : ℤ)) ⋙ pullPlus (shriek j)).obj x).IsLE
      ((0 : ℕ) : ℤ) :=
    fun x ↦ inferInstanceAs (((L₀ ⋙ pullPlus (shriek j)).obj x).IsLE _)
  have TS : (lerayShriekTopReadNatIso j p hp (e + d) ℓ hdj hS L₀ 0 t₃).hom.app x =
      (Hp _ (((0 : ℕ) : ℤ) + 2 * ((e + d : ℕ) : ℤ))).map ((derivedPush p).map
        ((exactPlusSingleNatIso (shriek j) ((0 : ℕ) : ℤ)).hom.app ((Hp _ ((0 : ℕ) : ℤ)).obj (L.obj x)) ≫
          (Sp _ ((0 : ℕ) : ℤ)).map
            ((shriek j).map ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).inv.app
              ((Hp _ ((0 : ℕ) : ℤ)).obj (L.obj x)))))) ≫ eqToHom (by simp; rfl) :=
    lerayShriekTopReadNatIso_single j p hp (e + d) ℓ hdj hS (L ⋙ Hp _ ((0 : ℕ) : ℤ)) t₃ x
  have hhir := hp_index (n := ((0 : ℕ) : ℤ) + 2 * (e : ℤ)) (m := ((2 * e : ℕ) : ℤ)) (by push_cast; ring)
    ((lerayShriekAb i r).map κ)
  have hcs := hp_index (n := ((0 : ℕ) : ℤ) + 2 * ((e + d : ℕ) : ℤ)) (m := ((2 * e : ℕ) : ℤ) + 2 * (d : ℤ))
    (by push_cast; ring) ((lerayShriekAb j p).map κ)
  have hs1 : (Hp _ (2 * (e : ℤ))).map ((derivedPush r).map ((Sp _ 0).map ((shriek i).map
        ((Hp _ ((0 : ℕ) : ℤ)).map κ)))) ≫
      (Hp _ (2 * (e : ℤ))).map ((derivedPush r).map ((Sp _ 0).map ((shriek i).map
        ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).hom.app ((Hp _ ((0 : ℕ) : ℤ)).obj (L.obj x)))))) =
      𝟙 _ := by
    rw [hk0]
    simp only [← Functor.map_comp, Iso.inv_hom_id_app]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
  have R : (Hp _ (2 * ((e + d : ℕ) : ℤ))).map ((derivedPush p).map ((Sp _ 0).map ((shriek j).map
        ((Hp _ ((0 : ℕ) : ℤ)).map κ)))) =
      (Hp _ (2 * ((e + d : ℕ) : ℤ))).map ((derivedPush p).map
          ((exactPlusSingleNatIso (shriek j) ((0 : ℕ) : ℤ)).inv.app ((Hp _ ((0 : ℕ) : ℤ)).obj (L.obj x)))) ≫
        eqToHom (by simp; rfl) ≫
        (lerayShriekTopReadNatIso j p hp (e + d) ℓ hdj hS L₀ 0 t₃).hom.app x := by
    rw [TS, hk0, hp_index (n := 2 * ((e + d : ℕ) : ℤ)) (m := ((0 : ℕ) : ℤ) + 2 * ((e + d : ℕ) : ℤ)) (by simp)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, ← Functor.map_comp, Iso.inv_hom_id_app_assoc]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, ← Functor.map_comp, ← Functor.map_comp,
      Iso.inv_hom_id_app_assoc]
    rfl
  exact two_abs (shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp _ (2 * (d : ℤ)))
    ((lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (2 * e) ℓ hd hS L hL t₂).hom.app x)
    ((lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (2 * e) ℓ hd hS L₀ hL₀ t₄).hom.app x)
    ((Hp _ (((2 * e : ℕ) : ℤ) + 2 * (d : ℤ))).map ((lerayShriekAb j p).map κ))
    ((Hp _ ((2 * e : ℕ) : ℤ)).map ((lerayShriekAb i r).map κ))
    ((Hp _ (((0 : ℕ) : ℤ) + 2 * (e : ℤ))).map ((lerayShriekAb i r).map κ)) _ _ hhir
    ((lerayShriekTopReadNatIso i r hr e ℓ he hY L 0 t₁).hom.app x)
    ((lerayShriekTopReadNatIso i r hr e ℓ he hY L₀ 0 t₃).hom.app x) _ _ hs1 N2 N1
    ((lerayShriekTopReadNatIso j p hp (e + d) ℓ hdj hS L 0 t₁).hom.app x) _
    ((Hp _ (((0 : ℕ) : ℤ) + 2 * ((e + d : ℕ) : ℤ))).map ((lerayShriekAb j p).map κ))
    ((lerayShriekTopReadNatIso j p hp (e + d) ℓ hdj hS L₀ 0 t₃).hom.app x) _ _ _ _ _ hcs R N3

end WeilConjectures.Etale
end

end
