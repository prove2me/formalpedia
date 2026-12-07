-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekTopReadNatIso_single
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:20:02.827187+00:00
-- url     : https://prove2.me/submissions/762e0b2c-0bf1-47f4-818b-7f015ae81850

import Mathlib
import Definitions.hex_6a.hex_3b.Def_WeilConjectures_Etale_LerayShriekTopReadNatIsoSingleDefs
import Theorems.hex_5e.hex_4c.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_hom_app
import Theorems.hex_c3.hex_2c.Thm_WeilConjectures_Homological_exactPlusSingle_homology
import Theorems.hex_0d.hex_60.Thm_WeilConjectures_Homological_homology_injective_isLE
import Theorems.hex_ce.hex_79.Thm_WeilConjectures_Homological_topKappa_homology
import Theorems.hex_85.hex_71.Thm_WeilConjectures_Homological_topReadShiftIso_heq

attribute [local instance] WeilConjectures.Etale.tsShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekTopReadNatIso_single`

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
open WeilConjectures.PoincareDuality.TraceFK (exactPlusHomologyNatIso exactPlusSingleNatIso lerayShriekTopReadNatIso rightDerivedSingleHomologyNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat

local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private lemma app_of_heq_refl {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] {G₁ G₂ G : 𝒞 ⥤ 𝒟}
    (h₁ : G₁ = G) (h₂ : G₂ = G) (e : G₁ ≅ G₂) (he : HEq e (Iso.refl G)) (x : 𝒞) :
    e.hom.app x = eqToHom (by rw [h₁, h₂]) := by
  subst h₁ h₂
  cases eq_of_heq he
  simp

private lemma rdsh_zero_heq {A C : Type*} [Category* A] [Category* C] [Abelian A] [Abelian C]
    [HasDerivedCategory A] [HasDerivedCategory C] [EnoughInjectives A] (F : A ⥤ C) [F.Additive] (q : ℕ) :
    HEq (rightDerivedSingleHomologyNatIso F 0 q)
      (Iso.refl (DerivedCategory.Plus.singleFunctor A 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor C (q : ℤ))) := by
  have mpr_heq : ∀ {α β : Sort _} (h : α = β) (b : β), HEq (Eq.mpr h b) b := by
    intro _ _ h b; subst h; rfl
  delta rightDerivedSingleHomologyNatIso
  exact mpr_heq _ _

private theorem topReadShiftIso_zero_app {A C : Type*} [Category* A] [Category* C] [Abelian A] [Abelian C]
    [HasDerivedCategory A] [HasDerivedCategory C] [EnoughInjectives A] (F : A ⥤ C) [F.Additive] (d : ℕ)
    (N : A) :
    (topReadShiftIso F 0 d).hom.app N = eqToHom (by simp) := by
  apply app_of_heq_refl (G := DerivedCategory.Plus.singleFunctor A 0 ⋙ F.rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor C ((2 * d : ℕ) : ℤ))
  · simp
  · push_cast; rfl
  · exact (topReadShiftIso_heq F 0 d).trans (rdsh_zero_heq F (2 * d))

set_option backward.isDefEq.respectTransparency.types false in

/-- Top-degree edge isomorphism on a diagram concentrated in degree zero -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    [IsLocallyNoetherian S] [IsProper p] (hp : LocallyProjective K p)
    (d ℓ : ℕ) (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    [∀ x, ((G ⋙ DerivedCategory.Plus.singleFunctor _ ((0 : ℕ) : ℤ)).obj x).IsLE ((0 : ℕ) : ℤ)]
    [∀ x, (((G ⋙ DerivedCategory.Plus.singleFunctor _ ((0 : ℕ) : ℤ)) ⋙ pullPlus (shriek j)).obj x).IsLE
      ((0 : ℕ) : ℤ)]
    (h₁ : ∀ (x : D) (i : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((DerivedCategory.Plus.homologyFunctor _ i).obj
      ((G ⋙ DerivedCategory.Plus.singleFunctor _ ((0 : ℕ) : ℤ)).obj x)) = 0) (x : D) :
    (lerayShriekTopReadNatIso j p hp d ℓ hd hℓ (G ⋙ DerivedCategory.Plus.singleFunctor _ ((0 : ℕ) : ℤ))
        0 h₁).hom.app x =
      (DerivedCategory.Plus.homologyFunctor _ (((0 : ℕ) : ℤ) + 2 * (d : ℤ))).map ((derivedPush p).map
        ((exactPlusSingleNatIso (shriek j) ((0 : ℕ) : ℤ)).hom.app (G.obj x) ≫
          (DerivedCategory.Plus.singleFunctor _ ((0 : ℕ) : ℤ)).map
            ((shriek j).map ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).inv.app (G.obj x))))) ≫
        eqToHom (by simp) := by
  rw [lerayShriekTopReadNatIso_hom_app, topReadShiftIso_zero_app]
  congr 3
  have : ((𝟭 (DerivedCategory.Plus (SmallEtaleAbelianSheaf P))).obj
      (((G ⋙ DerivedCategory.Plus.singleFunctor _ ((0 : ℕ) : ℤ)) ⋙ pullPlus (shriek j)).obj x)).IsLE
      ((0 : ℕ) : ℤ) :=
    inferInstanceAs ((((G ⋙ DerivedCategory.Plus.singleFunctor _ ((0 : ℕ) : ℤ)) ⋙
      pullPlus (shriek j)).obj x).IsLE ((0 : ℕ) : ℤ))
  apply homology_injective_isLE
  rw [← cancel_mono ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf P)).hom.app _)]
  have kh := topKappa_homology ((G ⋙ DerivedCategory.Plus.singleFunctor _ ((0 : ℕ) : ℤ)) ⋙ pullPlus (shriek j))
    ((0 : ℕ) : ℤ) x
  have eh := exactPlusSingle_homology (shriek j) ((0 : ℕ) : ℤ) (G.obj x)
  simp only [Functor.map_comp, Category.assoc]
  have n1 := (sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf P)).hom.naturality
    ((exactPlusHomologyNatIso (shriek j) ((0 : ℕ) : ℤ)).hom.app
      ((G ⋙ DerivedCategory.Plus.singleFunctor _ ((0 : ℕ) : ℤ)).obj x))
  have n2 := (sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf P)).hom.naturality
    ((shriek j).map ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf X)).inv.app (G.obj x)))
  simp only [Functor.comp_map, Functor.id_map] at n1 n2
  erw [n1, n2, ← Functor.map_comp_assoc, reassoc_of% kh, reassoc_of% eh,
    ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end WeilConjectures.Etale
end

end
