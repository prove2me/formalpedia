-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_firstTop_unit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:46:17.858481+00:00
-- url     : https://prove2.me/submissions/82bd2bad-712d-414f-907f-71108831ddcd

import Mathlib
import Definitions.hex_43.hex_cd.Def_WeilConjectures_Etale_LerayShriekCornerAppDefs
import Theorems.hex_75.hex_1d.Thm_WeilConjectures_Etale_lerayShriekTopReadNatIso_single

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_firstTop_unit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayShriekTopReadNatIso exactPlusSingleNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.singleHomology from Definitions.hex_5d.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKTopEdgeReadbackNat
local notation "sH" => WeilConjectures.PoincareDuality.TraceFK.singleHomology
local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.s1ShriekLimits

private lemma hZ_abs {𝒜 𝒴 : Type*} [Category* 𝒜] [Category* 𝒴] (Hf : ℤ → 𝒜 ⥤ 𝒴) {n₁ n₂ n₃ : ℤ}
    (h₁₂ : n₁ = n₂) (h₃₁ : n₃ = n₁) {Z W W' : 𝒜} (sw : Z ⟶ W) (si : W ⟶ W') (sh : W' ⟶ W) (bi : W ⟶ Z)
    (hsi : si ≫ sh = 𝟙 W) (hsw : sw ≫ bi = 𝟙 Z) (p : (Hf n₁).obj Z = (Hf n₂).obj Z)
    (p' : (Hf n₂).obj W' = (Hf n₃).obj W') (p'' : (Hf n₃).obj Z = (Hf n₁).obj Z)
    (TRa : (Hf n₂).obj Z ⟶ (Hf n₃).obj W') (hTR : TRa = (Hf n₂).map (sw ≫ si) ≫ eqToHom p') :
    (eqToHom p ≫ TRa ≫ (Hf n₃).map sh) ≫ (Hf n₃).map bi ≫ eqToHom p'' = 𝟙 _ := by
  subst hTR h₁₂ h₃₁
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc, ← Functor.map_comp]
  rw [reassoc_of% hsi, hsw, CategoryTheory.Functor.map_id]

private lemma map_inv_hom {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (F : 𝒞 ⥤ 𝒟) {A B : 𝒞} (α : A ≅ B) :
    F.map α.inv ≫ F.map α.hom = 𝟙 _ := by
  simp

set_option backward.isDefEq.respectTransparency.types false in

/-- The top reading of a degree-zero step is inverse to the exchange in the fourth corner -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X T E M₁ M₂ : Scheme.{0}}
    (i₁ : X ⟶ M₁) [IsOpenImmersion i₁] (r₁ : M₁ ⟶ T) (i₂ : T ⟶ M₂) [IsOpenImmersion i₂] (r₂ : M₂ ⟶ E)
    [IsProper r₂] [IsLocallyNoetherian E] (hr₂ : LocallyProjective K r₂) (e ℓ : ℕ)
    (he₂ : ∀ s : E, topologicalKrullDim ↥((i₂ ≫ r₂).base ⁻¹' {s}) ≤ 0) (hE : IsUnit (ℓ : Γ(E, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    [∀ x, (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x).IsLE ((0 : ℕ) : ℤ)] [∀ x, ((((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)) ⋙ pullPlus (shriek i₂)).obj x).IsLE ((0 : ℕ) : ℤ)]
    (t₅ : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x)) = 0) (x : D) :
    (eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf E) n).obj ((lerayShriekAb i₂ r₂).obj (((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)).obj x)))
          (by simp : ((2 * 0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ))) ≫
        (lerayShriekTopReadNatIso i₂ r₂ hr₂ 0 ℓ he₂ hE ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) ⋙ Sp (SmallEtaleAbelianSheaf T) ((0 : ℕ) : ℤ)) 0 t₅).hom.app x ≫
        (Hp _ (2 * ((0 : ℕ) : ℤ))).map ((derivedPush r₂).map ((Sp _ 0).map ((shriek i₂).map
          ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf T)).hom.app ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj x)))))) ≫
      (derivedPush r₂ ⋙ Hp _ (2 * ((0 : ℕ) : ℤ))).map ((exactPlusSingleNatIso (shriek i₂) 0).inv.app
        ((Hp _ ((2 * e : ℕ) : ℤ)).obj ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)))) ≫
      eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf E) n).obj ((derivedPush r₂).obj
          ((pullPlus (shriek i₂)).obj ((Sp _ 0).obj ((Hp _ ((2 * e : ℕ) : ℤ)).obj ((lerayShriekAb i₁ r₁).obj ((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0).obj x)))))))
        (by simp : 2 * ((0 : ℕ) : ℤ) = ((2 * 0 : ℕ) : ℤ))) = 𝟙 _ := by
  have ts := lerayShriekTopReadNatIso_single i₂ r₂ hr₂ 0 ℓ he₂ hE (((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)) t₅ x
  refine hZ_abs (fun n ↦ derivedPush r₂ ⋙ Hp (SmallEtaleAbelianSheaf E) n) (n₁ := ((2 * 0 : ℕ) : ℤ))
    (n₂ := ((0 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ)) (n₃ := 2 * ((0 : ℕ) : ℤ)) (by simp) (by simp)
    _ _ _ _ ?_ ?_ _ _ _ _ ts
  · exact map_inv_hom (shriek i₂ ⋙ Sp (SmallEtaleAbelianSheaf M₂) ((0 : ℕ) : ℤ))
      ((sH ((0 : ℕ) : ℤ) : _ ≅ 𝟭 (SmallEtaleAbelianSheaf T)).app ((((G ⋙ Sp (SmallEtaleAbelianSheaf X) 0) ⋙ lerayShriekAb i₁ r₁) ⋙ Hp (SmallEtaleAbelianSheaf T) ((2 * e : ℕ) : ℤ)).obj x))
  · exact Iso.hom_inv_id_app _ _

end WeilConjectures.Etale
end

end
