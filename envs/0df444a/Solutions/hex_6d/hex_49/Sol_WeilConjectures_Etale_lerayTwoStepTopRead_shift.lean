-- Prove2me | solution 1 for WeilConjectures.Etale.lerayTwoStepTopRead_shift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:10:10.213726+00:00
-- url     : https://prove2.me/submissions/ea478e82-2d5a-4217-80ca-f8982e4b81bb

import Mathlib
import Definitions.hex_e3.hex_5b.Def_WeilConjectures_Etale_LerayTwoStepTopReadShiftDefs
import Theorems.hex_10.hex_09.Thm_WeilConjectures_Etale_lerayProjectiveEdgeNatIso_app
import Theorems.hex_c7.hex_f0.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_single_shift
import Theorems.hex_5b.hex_b8.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_truncation_shift
import Theorems.hex_83.hex_ee.Thm_WeilConjectures_Homological_ShiftStep_singleRead_comp_concentrated
import Theorems.hex_0b.hex_74.Thm_WeilConjectures_Homological_ShiftStep_singleRead_zero_heq
import Theorems.hex_b1.hex_0d.Thm_WeilConjectures_Homological_lerayProjectiveCompositionNatIso_singleRead
import Theorems.hex_f8.hex_37.Thm_WeilConjectures_Homological_pullPlus_isLE
import Theorems.hex_ce.hex_79.Thm_WeilConjectures_Homological_topKappa_homology

attribute [local instance] WeilConjectures.Etale.tzShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayTwoStepTopRead_shift`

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
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective rfShift)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (exactPlusSingleNatIso topTruncationNatIso lerayShriekAb lerayShriekTopReadNatIso LerayLevelDiagram lerayProjectiveEdgeNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem tz_core {C : Type*} [Category C] {X0 X1 X2 X3 X4 X9 V1 Y2 Y3 Y4 Y5 Y6 W1 Z1 : C}
    {aN : X0 ⟶ X1} {tN : X1 ⟶ X2} {sN : X2 ⟶ X3} {uN : X3 ⟶ X4} {FψN : X4 ⟶ X9}
    {J : X0 ⟶ V1} {e1 : V1 ⟶ Y2} {a0 : Y2 ⟶ Y3} {t0 : Y3 ⟶ Y4} {s0 : Y4 ⟶ Y5} {u0 : Y5 ⟶ Y6}
    {Fψ0 : Y6 ⟶ X9} {Rρ : X3 ⟶ Y5} {Rχ : Y5 ⟶ Z1} {u' : Z1 ⟶ X9} {Sg : X1 ⟶ W1} {a0' : V1 ⟶ W1}
    {t0' : W1 ⟶ Y5}
    (h1 : uN ≫ FψN = Rρ ≫ Rχ ≫ u') (h2 : u0 ≫ Fψ0 = Rχ ≫ u') (h3 : tN ≫ sN ≫ Rρ = Sg ≫ t0')
    (h4 : aN ≫ Sg = J ≫ a0') (h5 : e1 ≫ a0 ≫ t0 ≫ s0 = a0' ≫ t0') :
    (aN ≫ tN ≫ sN ≫ uN) ≫ FψN = J ≫ e1 ≫ (a0 ≫ t0 ≫ s0 ≫ u0) ≫ Fψ0 := by
  simp only [Category.assoc]
  rw [h1, reassoc_of% h3, reassoc_of% h4, h2, reassoc_of% h5]

private theorem tz_hp_conj {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜] (k1 k2 : ℤ)
    (hk : k1 = k2) {U V W : DerivedCategory.Plus 𝒜} (f : U ⟶ V) (g : V ⟶ W)
    (e1 : (Hp 𝒜 k2).obj U ⟶ (Hp 𝒜 k1).obj U) (he1 : e1 = eqToHom (by rw [hk]))
    (s : (Hp 𝒜 k1).obj W ⟶ (Hp 𝒜 k2).obj W) (hs : s = eqToHom (by rw [hk])) :
    e1 ≫ (Hp 𝒜 k1).map f ≫ (Hp 𝒜 k1).map g ≫ s = (Hp 𝒜 k2).map f ≫ (Hp 𝒜 k2).map g := by
  subst hk; subst he1; subst hs; simp

private theorem tz_app_of_heq {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] {F G : 𝒞 ⥤ 𝒟} (e : F ≅ G)
    (hFG : F = G) (h : HEq e (Iso.refl G)) (N : 𝒞) : e.hom.app N = eqToHom (by rw [hFG]) := by
  subst hFG; rw [eq_of_heq h]; simp

private theorem tz_sr0 {𝒜 ℬ : Type*} [Category* 𝒜] [Category* ℬ] [Abelian 𝒜] [Abelian ℬ]
    [HasDerivedCategory 𝒜] [HasDerivedCategory ℬ] {Φ : DerivedCategory.Plus 𝒜 ⥤ DerivedCategory.Plus ℬ}
    (σ : ShiftStep Φ) [IsIso σ] (m : ℕ) (N : 𝒜) :
    (σ.singleRead 0 m).hom.app N = eqToHom (by simp) :=
  tz_app_of_heq _ (by simp) (ShiftStep.singleRead_zero_heq σ m) N

private theorem tz_nat {Y Q S : Scheme.{0}} (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) (m : ℤ)
    {W W₂ W₃ : SmallEtaleAbelianSheaf Y} (e : W ⟶ W) (he : e = 𝟙 W) (ρ : W ⟶ W₂) (χ : W₂ ⟶ W₃) :
    (Hp _ m).map ((smallEtalePushforward q).rightDerivedFunctorPlus.map
        ((exactPlusSingleNatIso (shriek k) 0).hom.app W)) ≫
      (shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp _ m).map (e ≫ ρ ≫ χ) =
    (Hp _ m).map ((lerayShriekAb k q).map ((Sp _ 0).map ρ)) ≫
      (Hp _ m).map ((lerayShriekAb k q).map ((Sp _ 0).map χ)) ≫
      (Hp _ m).map ((smallEtalePushforward q).rightDerivedFunctorPlus.map
        ((exactPlusSingleNatIso (shriek k) 0).hom.app W₃)) := by
  subst he
  have hn := (exactPlusSingleNatIso (shriek k) 0).hom.naturality (ρ ≫ χ)
  simp only [Functor.comp_map] at hn
  have h' : (Hp _ m).map ((smallEtalePushforward q).rightDerivedFunctorPlus.map
        ((exactPlusSingleNatIso (shriek k) 0).hom.app W ≫ (Sp _ 0).map ((shriek k).map (ρ ≫ χ)))) =
      (Hp _ m).map ((smallEtalePushforward q).rightDerivedFunctorPlus.map
        ((pullPlus (shriek k)).map ((Sp _ 0).map (ρ ≫ χ)) ≫ (exactPlusSingleNatIso (shriek k) 0).hom.app W₃)) := by
    rw [hn]
  simp only [Functor.map_comp] at h'
  simp only [Category.id_comp, Functor.comp_map, Functor.map_comp]
  exact h'

private theorem tz_nat0 {Y Q S : Scheme.{0}} (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) (m : ℤ)
    {W W₃ : SmallEtaleAbelianSheaf Y} (e ρ : W ⟶ W) (he : e = 𝟙 W) (hρ : ρ = 𝟙 W) (χ : W ⟶ W₃) :
    (Hp _ m).map ((smallEtalePushforward q).rightDerivedFunctorPlus.map
        ((exactPlusSingleNatIso (shriek k) 0).hom.app W)) ≫
      (shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp _ m).map (e ≫ ρ ≫ χ) =
    (Hp _ m).map ((lerayShriekAb k q).map ((Sp _ 0).map χ)) ≫
      (Hp _ m).map ((smallEtalePushforward q).rightDerivedFunctorPlus.map
        ((exactPlusSingleNatIso (shriek k) 0).hom.app W₃)) := by
  rw [tz_nat k q m e he ρ χ, hρ]
  simp

set_option backward.isDefEq.respectTransparency.types false in

/-- Two-step top reading: from a diagram in degree $n$ to the same diagram in degree zero -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S] [IsLocallyNoetherian Y]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (d ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (he : ∀ y : Y, topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ (0 : ℕ))
    (hY : IsUnit (ℓ : Γ(Y, ⊤))) (hS : IsUnit (ℓ : Γ(S, ⊤))) {D : Type*} [Category* D]
    (G : D ⥤ SmallEtaleAbelianSheaf X) (n : ℕ)
    (hG : ∀ a : ℤ, LerayLevelDiagram (G ⋙ Sp _ a))
    (hB : ∀ (a : ℕ) (x : D), ((lerayShriekAb i r).obj ((G ⋙ Sp _ (a : ℤ)).obj x)).IsLE (a : ℤ))
    [∀ x, ((G ⋙ Sp _ (n : ℤ)).obj x).IsLE (n : ℤ)]
    [∀ x, (((G ⋙ Sp _ (n : ℤ)) ⋙ pullPlus (shriek i)).obj x).IsLE (n : ℤ)]
    [∀ x, ((lerayShriekAb i r).obj ((G ⋙ Sp _ (n : ℤ)).obj x)).IsLE ((n + 2 * 0 : ℕ) : ℤ)]
    [∀ x, ((G ⋙ Sp _ ((0 : ℕ) : ℤ)).obj x).IsLE ((0 : ℕ) : ℤ)]
    [∀ x, (((G ⋙ Sp _ ((0 : ℕ) : ℤ)) ⋙ pullPlus (shriek i)).obj x).IsLE ((0 : ℕ) : ℤ)]
    [∀ x, ((lerayShriekAb i r).obj ((G ⋙ Sp _ ((0 : ℕ) : ℤ)).obj x)).IsLE ((2 * 0 : ℕ) : ℤ)]
    (t₁ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((G ⋙ Sp _ (n : ℤ)).obj x)) = 0)
    (t₂ : ∀ (x : D) (a : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i r).obj ((G ⋙ Sp _ (n : ℤ)).obj x))) = 0)
    (t₃ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((G ⋙ Sp _ ((0 : ℕ) : ℤ)).obj x)) = 0)
    (t₄ : ∀ (x : D) (a : ℤ), ∃ N : ℕ,
      (ℓ ^ N) • 𝟙 ((Hp _ a).obj ((lerayShriekAb i r).obj ((G ⋙ Sp _ ((0 : ℕ) : ℤ)).obj x))) = 0)
    (x : D) :
    (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (n + 2 * 0) ℓ hd hS (G ⋙ Sp _ (n : ℤ)) (hG _)
        t₂).hom.app x ≫
        (shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp _ (2 * (d : ℤ))).map
          (eqToHom (by push_cast; rfl) ≫
            (lerayShriekTopReadNatIso i r hr 0 ℓ he hY (G ⋙ Sp _ (n : ℤ)) n t₁).hom.app x ≫
            (Hp _ (2 * ((0 : ℕ) : ℤ))).map ((derivedPush r).map ((Sp _ 0).map ((shriek i).map
              ((sH (n : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).hom.app (G.obj x)))))) =
      (ShiftStep.singleRead (ShiftStep.comp (ShiftStep.ofCommShift (pullPlus (shriek j)))
          (rfShift (smallEtalePushforward p))) n (2 * d)).hom.app (G.obj x) ≫
        eqToHom (by rw [show ((2 * d : ℕ) : ℤ) = ((2 * 0 : ℕ) : ℤ) + 2 * (d : ℤ) by push_cast; ring]; rfl) ≫
        (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (2 * 0) ℓ hd hS (G ⋙ Sp _ ((0 : ℕ) : ℤ)) (hG _)
          t₄).hom.app x ≫
        (shriek k ⋙ Sp _ 0 ⋙ derivedPush q ⋙ Hp _ (2 * (d : ℤ))).map
          (eqToHom (by push_cast; rfl) ≫
            (lerayShriekTopReadNatIso i r hr 0 ℓ he hY (G ⋙ Sp _ ((0 : ℕ) : ℤ)) 0 t₃).hom.app x ≫
            (Hp _ (2 * ((0 : ℕ) : ℤ))).map ((derivedPush r).map ((Sp _ 0).map ((shriek i).map
              ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).hom.app (G.obj x)))))) := by
  haveI iN : ∀ x, (((G ⋙ Sp _ (n : ℤ)) ⋙ lerayShriekAb i r).obj x).IsLE ((n + 2 * 0 : ℕ) : ℤ) := fun x =>
    inferInstanceAs (((lerayShriekAb i r).obj ((G ⋙ Sp _ (n : ℤ)).obj x)).IsLE ((n + 2 * 0 : ℕ) : ℤ))
  haveI iNk : ∀ x, ((((G ⋙ Sp _ (n : ℤ)) ⋙ lerayShriekAb i r) ⋙ pullPlus (shriek k)).obj x).IsLE
      ((n + 2 * 0 : ℕ) : ℤ) := fun x => pullPlus_isLE (shriek k) _ _
  haveI i0 : ∀ x, (((G ⋙ Sp _ ((0 : ℕ) : ℤ)) ⋙ lerayShriekAb i r).obj x).IsLE ((2 * 0 : ℕ) : ℤ) := fun x =>
    inferInstanceAs (((lerayShriekAb i r).obj ((G ⋙ Sp _ ((0 : ℕ) : ℤ)).obj x)).IsLE ((2 * 0 : ℕ) : ℤ))
  haveI i0k : ∀ x, ((((G ⋙ Sp _ ((0 : ℕ) : ℤ)) ⋙ lerayShriekAb i r) ⋙ pullPlus (shriek k)).obj x).IsLE
      ((2 * 0 : ℕ) : ℤ) := fun x => pullPlus_isLE (shriek k) _ _
  rw [lerayProjectiveEdgeNatIso_app w j p k q i r hp hq hr h d (n + 2 * 0) ℓ hd hS (G ⋙ Sp _ (n : ℤ)) (hG _) t₂ x,
    lerayProjectiveEdgeNatIso_app w j p k q i r hp hq hr h d (2 * 0) ℓ hd hS (G ⋙ Sp _ ((0 : ℕ) : ℤ)) (hG _) t₄ x,
    lerayShriekTopReadNatIso_truncation_shift k q hq d ℓ hd hS ((G ⋙ Sp _ (n : ℤ)) ⋙ lerayShriekAb i r)
      (n + 2 * 0) t₂ x,
    lerayShriekTopReadNatIso_truncation_shift k q hq d ℓ hd hS ((G ⋙ Sp _ ((0 : ℕ) : ℤ)) ⋙ lerayShriekAb i r)
      (2 * 0) t₄ x,
    lerayShriekTopReadNatIso_single_shift i r hr 0 ℓ he hY G n t₁ x,
    lerayShriekTopReadNatIso_single_shift i r hr 0 ℓ he hY G 0 t₃ x]
  have hρ0 : (((ShiftStep.ofCommShift (pullPlus (shriek i))).comp (rfShift (smallEtalePushforward r))).singleRead
      0 (2 * 0)).hom.app (G.obj x) = 𝟙 _ :=
    (tz_sr0 _ _ _).trans (eqToHom_refl _ _)
  have hl : WeilConjectures.PoincareDuality.TraceFK.lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h (G ⋙ Sp _ 0) (hG 0) =
      WeilConjectures.PoincareDuality.TraceFK.lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h (G ⋙ Sp _ ((0 : ℕ) : ℤ)) (hG _) := rfl
  have h4 := lerayProjectiveCompositionNatIso_singleRead w j p k q i r hp hq hr h G hG n (2 * d) x
  rw [hl] at h4
  exact tz_core
    (tz_nat k q _ _ (eqToHom_refl _ _) _ _)
    (tz_nat0 k q _ _ _ (eqToHom_refl _ _) hρ0 _)
    (ShiftStep.singleRead_comp_concentrated
      ((ShiftStep.ofCommShift (pullPlus (shriek i))).comp (rfShift (smallEtalePushforward r)))
      ((ShiftStep.ofCommShift (pullPlus (shriek k))).comp (rfShift (smallEtalePushforward q))) (G.obj x)
      (fun a => hB a x)
      (fun a : ℕ =>
        haveI : ∀ x, ((((G ⋙ Sp _ (a : ℤ)) ⋙ lerayShriekAb i r)).obj x).IsLE (a : ℤ) := fun x => hB a x
        (DerivedCategory.Plus.TStructure.t.truncGEπ (a : ℤ)).app
            (((G ⋙ Sp _ (a : ℤ)) ⋙ lerayShriekAb i r).obj x) ≫
          (topTruncationNatIso ((G ⋙ Sp _ (a : ℤ)) ⋙ lerayShriekAb i r) (a : ℤ)).hom.app x)
      (fun a : ℕ =>
        haveI : ∀ x, ((((G ⋙ Sp _ (a : ℤ)) ⋙ lerayShriekAb i r)).obj x).IsLE (a : ℤ) := fun x => hB a x
        topKappa_homology ((G ⋙ Sp _ (a : ℤ)) ⋙ lerayShriekAb i r) (a : ℤ) x)
      n (2 * d))
    h4
    (tz_hp_conj _ _ (by push_cast; ring) _ _ _ rfl _ (tz_sr0 _ _ _))

end WeilConjectures.Etale
end

end
