-- Prove2me | solution 1 for WeilConjectures.Etale.lerayDominatedNatIso_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:59:14.080305+00:00
-- url     : https://prove2.me/submissions/dd7fde0f-f7e3-492b-8703-5598027ee432

import Mathlib
import Theorems.hex_c2.hex_07.Thm_WeilConjectures_Etale_DerivedPushCocycle_derivedPushCompositionNatIso_assoc
import Theorems.hex_60.hex_44.Thm_WeilConjectures_Etale_dominatedInnerIso_comp
import Theorems.hex_62.hex_12.Thm_WeilConjectures_Etale_lerayDominatedNatIso_hom_app

attribute [local instance] WeilConjectures.Etale.sq1ShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayDominatedNatIso_cocycle`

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
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayDominatedNatIso LerayLevelDiagram derivedPushCompositionNatIso)
open WeilConjectures.Etale.DerivedPushCocycle (derivedPushCompositionNatIso_assoc)


namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Lectures

variable {K : Type}
  [Field K]
  [PerfectField K]
  {X P T S : Scheme.{0}}
  (j : X ⟶ P)
  [IsOpenImmersion j]
  (p : P ⟶ S)
  (a : T ⟶ P)
  [IsProper a]
  (u : X ⟶ T)
  [IsOpenImmersion u]
  {D : Type*}
  [Category* D]
  (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
  (hE : LerayLevelDiagram E)

end Lectures

private theorem chainOuter {C : Type*} [Category* C] {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ Y₆ Y₇ : C}
    (A : Y₀ ⟶ Y₁) (RpD : Y₁ ⟶ Y₂) (RpRy : Y₂ ⟶ Y₃) (Rpc : Y₃ ⟶ Y₄)
    (e : Y₀ ⟶ Y₅) (B : Y₅ ⟶ Y₆) (Cm : Y₆ ⟶ Y₂) (Ry : Y₆ ⟶ Y₇) (C' : Y₇ ⟶ Y₃)
    (hc : A ≫ RpD = e ≫ B ≫ Cm) (nat : Ry ≫ C' = Cm ≫ RpRy) :
    A ≫ RpD ≫ RpRy ≫ Rpc = e ≫ B ≫ Ry ≫ C' ≫ Rpc := by
  rw [reassoc_of% hc, reassoc_of% nat]

variable {K : Type} [Field K] [PerfectField K] {X P S T₁ T₃ : Scheme.{0}}
  (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
  (a₁ : T₁ ⟶ P) [IsProper a₁] (ha₁ : LocallyProjective K a₁)
  (u₁ : X ⟶ T₁) [IsOpenImmersion u₁] (H₁ : IsPullback u₁ (𝟙 X) a₁ j)
  (r : T₃ ⟶ T₁) [IsProper r] (hr : LocallyProjective K r)
  (u₃ : X ⟶ T₃) [IsOpenImmersion u₃] (H₃ : IsPullback u₃ (𝟙 X) r u₁)
  [IsProper (r ≫ a₁)] (hra : LocallyProjective K (r ≫ a₁)) (H₁₃ : IsPullback u₃ (𝟙 X) (r ≫ a₁) j)
  {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
  (hE : LerayLevelDiagram E)

/-- Cocycle condition for comparisons along dominating models -/
theorem _root_.solution :
    lerayDominatedNatIso j p (r ≫ a₁) hra u₃ H₁₃ E hE =
      eqToIso (by rw [Category.assoc]) ≪≫ lerayDominatedNatIso u₁ (a₁ ≫ p) r hr u₃ H₃ E hE ≪≫
        lerayDominatedNatIso j p a₁ ha₁ u₁ H₁ E hE := by
  apply Iso.ext
  refine NatTrans.ext (funext fun x ↦ ?_)
  simp only [Iso.trans_hom, NatTrans.comp_app, eqToIso.hom]
  rw [lerayDominatedNatIso_hom_app, lerayDominatedNatIso_hom_app, lerayDominatedNatIso_hom_app,
    dominatedInnerIso_comp j a₁ ha₁ u₁ H₁ r hr u₃ H₃ hra H₁₃ E hE x, Functor.map_comp, Functor.map_comp]
  let J₃ := (pullPlus (shriek u₃)).obj (E.obj x)
  have hc := congr_app (derivedPushCompositionNatIso_assoc r a₁ p) J₃
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.comp_id] at hc
  have nat := (derivedPushCompositionNatIso a₁ p).hom.naturality
    ((dominatedInnerIso u₁ r hr u₃ H₃ E hE).hom.app x)
  simp only [Functor.comp_map] at nat
  have he : (eqToHom (congrArg (fun m ↦ derivedPush m) (Category.assoc r a₁ p))).app J₃ =
      (eqToHom (by rw [Category.assoc] : E ⋙ lerayShriekAb u₃ ((r ≫ a₁) ≫ p) =
        E ⋙ lerayShriekAb u₃ (r ≫ a₁ ≫ p))).app x := by
    simp only [eqToHom_app]
  rw [he] at hc
  simp only [Category.assoc]
  exact chainOuter _ _ _ _ _ _ _ _ _ hc nat

end WeilConjectures.Etale
end

end
