-- Prove2me | solution 1 for WeilConjectures.Etale.lerayShriekCorner_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:46:15.481588+00:00
-- url     : https://prove2.me/submissions/36b5212b-1228-4705-8e97-6621bc4d8e10

import Mathlib
import Definitions.hex_43.hex_cd.Def_WeilConjectures_Etale_LerayShriekCornerAppDefs
import Definitions.hex_47.hex_a4.Def_WeilConjectures_Etale_LerayShriekLevelsHeavy

attribute [local instance] WeilConjectures.Etale.s1ShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayShriekCorner_app`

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
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayProjectiveEdgeNatIso exactPlusSingleNatIso shriekHigherNatIso derivedShriekHigher)

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

private theorem eqMp_heq' {α β : Sort _} (h : α = β) (a : α) : HEq (Eq.mp h a) a := by
  subst h; rfl

private theorem app_heq {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] {F F' G G' : 𝒞 ⥤ 𝒟}
    (hF : F = F') (hG : G = G') (X : F ≅ G) (Y : F' ≅ G') (hXY : HEq X Y) (x : 𝒞) :
    X.hom.app x = eqToHom (Functor.congr_obj hF x) ≫ Y.hom.app x ≫ eqToHom (Functor.congr_obj hG x).symm := by
  subst hF hG
  rw [eq_of_heq hXY]
  simp

private lemma family_index {𝒞 : Type*} [Category* 𝒞] {ι : Type*} {X Y : ι → 𝒞} (Φ : ∀ i, X i ⟶ Y i)
    {a b : ι} (hab : a = b) :
    Φ a = eqToHom (congrArg X hab) ≫ Φ b ≫ eqToHom (congrArg Y hab).symm := by
  subst hab
  simp

set_option backward.isDefEq.respectTransparency.types false in

/-- Components of the Leray corner isomorphism -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X Y S P Q M : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X] [IsLocallyNoetherian S]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) (d e ℓ : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d) (hS : IsUnit (ℓ : Γ(S, ⊤)))
    {D : Type*} [Category* D] (G : D ⥤ SmallEtaleAbelianSheaf X)
    (hG : LerayLevelDiagram (G ⋙ Sp (SmallEtaleAbelianSheaf X) 0))
    [∀ x, ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    (ht : ∀ (x : D) (a : ℤ), ∃ N : ℕ, (ℓ ^ N) • 𝟙 ((Hp _ a).obj
      ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x))) = 0) (x : D) :
    (lerayShriekCorner w j p k q i r hp hq hr h d e ℓ hd hS G hG ht).hom.app x =
      (shriekHigherNatIso j p (2 * (d + e))).inv.app (G.obj x) ≫
      eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf S) n).obj
        ((lerayShriekAb j p).obj ((G ⋙ Sp _ 0).obj x)))
        (by push_cast; ring : (((2 * (d + e) : ℕ) : ℤ)) = ((2 * e : ℕ) : ℤ) + 2 * (d : ℤ))) ≫
      (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (2 * e) ℓ hd hS (G ⋙ Sp _ 0) hG ht).hom.app x ≫
      (derivedPush q ⋙ Hp _ (2 * (d : ℤ))).map ((exactPlusSingleNatIso (shriek k) 0).inv.app
        ((Hp _ ((2 * e : ℕ) : ℤ)).obj ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x)))) ≫
      eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf S) n).obj ((derivedPush q).obj
          ((pullPlus (shriek k)).obj ((Sp _ 0).obj ((Hp _ ((2 * e : ℕ) : ℤ)).obj
            ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x)))))))
        (by push_cast; ring : 2 * (d : ℤ) = ((2 * d : ℕ) : ℤ))) ≫
      (derivedShriekHigher k q ((2 * d : ℕ) : ℤ)).map ((shriekHigherNatIso i r (2 * e)).hom.app (G.obj x)) ≫
      (shriekHigherNatIso k q (2 * d)).hom.app ((RfShriek.higher i r (2 * e)).obj (G.obj x)) := by
  have hsum : (((2 * (d + e) : ℕ) : ℤ)) = 2 * ((d : ℤ) + (e : ℤ)) := by push_cast; rfl
  have hd' : (((2 * d : ℕ) : ℤ)) = 2 * (d : ℤ) := by push_cast; rfl
  have he' : (((2 * e : ℕ) : ℤ)) = 2 * (e : ℤ) := by push_cast; rfl
  have hsum' : (((2 * e : ℕ) : ℤ)) + 2 * (d : ℤ) = 2 * ((d : ℤ) + (e : ℤ)) := by rw [he']; ring
  obtain ⟨CL, hCL, hc⟩ : ∃ CL : G ⋙ derivedShriekHigher j p (((2 * (d + e) : ℕ) : ℤ)) ≅
        G ⋙ derivedShriekHigher i r (((2 * e : ℕ) : ℤ)) ⋙ derivedShriekHigher k q (((2 * d : ℕ) : ℤ)),
      HEq CL (lerayShriekLevels w j p k q i r hp hq hr h d e ℓ hd hS G hG ht) ∧
      ∀ x, (lerayShriekCorner w j p k q i r hp hq hr h d e ℓ hd hS G hG ht).hom.app x =
        (shriekHigherNatIso j p (2 * (d + e))).inv.app (G.obj x) ≫ CL.hom.app x ≫
          (derivedShriekHigher k q (((2 * d : ℕ) : ℤ))).map
            ((shriekHigherNatIso i r (2 * e)).hom.app (G.obj x)) ≫
          (shriekHigherNatIso k q (2 * d)).hom.app ((RfShriek.higher i r (2 * e)).obj (G.obj x)) :=
    ⟨_, eqMp_heq' _ _, fun _ => rfl⟩
  obtain ⟨h₁, hh₁, hl⟩ : ∃ h₁ : (G ⋙ Sp _ 0) ⋙ lerayShriekAb j p ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * ((d : ℤ) + (e : ℤ))) ≅
        (G ⋙ Sp _ 0) ⋙ lerayShriekAb i r ⋙ Hp (SmallEtaleAbelianSheaf Y) (2 * (e : ℤ)) ⋙ shriek k ⋙
          Sp _ 0 ⋙ derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ)),
      HEq h₁ (lerayProjectiveEdgeNatIso w j p k q i r hp hq hr h d (2 * e) ℓ hd hS (G ⋙ Sp _ 0) hG ht) ∧
      ∀ x, (lerayShriekLevels w j p k q i r hp hq hr h d e ℓ hd hS G hG ht).hom.app x =
        h₁.hom.app x ≫ (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map
          ((exactPlusSingleNatIso (shriek k) 0).inv.app
            ((Hp (SmallEtaleAbelianSheaf Y) (2 * (e : ℤ))).obj ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x)))) :=
    ⟨_, by first | exact cast_heq _ _ | exact eqMp_heq' _ _, fun _ => rfl⟩
  rw [hc x, app_heq (by rw [hsum]) (by rw [he', hd']) CL _ hCL x, hl x,
    app_heq (by rw [hsum']) (by rw [he']) h₁ _ hh₁ x]
  have hΦ := family_index (fun n ↦ (derivedPush q ⋙ Hp (SmallEtaleAbelianSheaf S) (2 * (d : ℤ))).map
    ((exactPlusSingleNatIso (shriek k) 0).inv.app
      ((Hp (SmallEtaleAbelianSheaf Y) n).obj ((lerayShriekAb i r).obj ((G ⋙ Sp _ 0).obj x))))) he'
  beta_reduce at hΦ
  rw [hΦ]
  simp only [Category.assoc, eqToHom_trans_assoc]

end WeilConjectures.Etale
end

end
