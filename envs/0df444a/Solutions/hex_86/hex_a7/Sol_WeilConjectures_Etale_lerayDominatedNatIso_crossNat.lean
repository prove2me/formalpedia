-- Prove2me | solution 1 for WeilConjectures.Etale.lerayDominatedNatIso_crossNat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:57:06.475158+00:00
-- url     : https://prove2.me/submissions/8a911f5b-a552-4d96-b83e-8efff3307343

import Mathlib
import Definitions.hex_35.hex_fb.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNatHeavy
import Theorems.hex_0d.hex_79.Thm_WeilConjectures_Etale_lerayOpenExchangeNatIso_crossNat

attribute [local instance] WeilConjectures.Etale.bc5e10aShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayDominatedNatIso_crossNat`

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
open WeilConjectures.TraceFormula.Additivity (pullPlus LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayDominatedNatIso LerayLevelDiagram lerayOpenExchangeNatIso derivedPushCompositionNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.shriekPushId from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Abstract

variable {D₁ D₂ C A : Type*} [Category* D₁] [Category* D₂] [Category* C] [Category* A]

private theorem inv_square {E₁ : D₁ ⥤ C} {E₂ : D₂ ⥤ C} {F G : C ⥤ A} (α₁ : E₁ ⋙ F ≅ E₁ ⋙ G)
    (α₂ : E₂ ⋙ F ≅ E₂ ⋙ G) {x₁ : D₁} {x₂ : D₂} (f : E₁.obj x₁ ⟶ E₂.obj x₂)
    (h : α₁.hom.app x₁ ≫ G.map f = F.map f ≫ α₂.hom.app x₂) :
    α₁.inv.app x₁ ≫ F.map f = G.map f ≫ α₂.inv.app x₂ := by
  have := congrArg (fun t => α₁.inv.app x₁ ≫ t ≫ α₂.inv.app x₂) h
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app] at this
  erw [Category.comp_id] at this
  exact this.symm

end Abstract

private theorem dom_abstract {D₁ D₂ C₀ T₀ M N : Type*} [Category* D₁] [Category* D₂] [Category* C₀]
    [Category* T₀] [Category* M] [Category* N]
    (U : C₀ ⥤ T₀) (Pa : T₀ ⥤ M) (F : M ⥤ N) (Pap : T₀ ⥤ N) (J : C₀ ⥤ M) (L₀ : C₀ ⥤ C₀) (Bu : C₀ ⥤ M)
    (γ : Pap ≅ Pa ⋙ F) (σ : L₀ ≅ 𝟭 C₀) (hB : Bu = U ⋙ Pa)
    (E₁ : D₁ ⥤ C₀) (E₂ : D₂ ⥤ C₀) (b₁ : E₁ ⋙ L₀ ⋙ J ≅ E₁ ⋙ Bu) (b₂ : E₂ ⋙ L₀ ⋙ J ≅ E₂ ⋙ Bu)
    (bu₁ : E₁ ⋙ Bu = E₁ ⋙ (U ⋙ Pa)) (bu₂ : E₂ ⋙ Bu = E₂ ⋙ (U ⋙ Pa))
    (dom₁ : E₁ ⋙ (U ⋙ Pap) ≅ E₁ ⋙ (J ⋙ F))
    (hd₁ : dom₁ = Functor.isoWhiskerLeft E₁ (Functor.isoWhiskerLeft U γ ≪≫ (Functor.associator U Pa F).symm) ≪≫
      (Functor.associator E₁ (U ⋙ Pa) F).symm ≪≫
      Functor.isoWhiskerRight ((eqToIso bu₁).symm ≪≫ b₁.symm ≪≫ (Functor.associator E₁ L₀ J).symm ≪≫
        Functor.isoWhiskerRight (Functor.isoWhiskerLeft E₁ σ ≪≫ Functor.rightUnitor E₁) J) F ≪≫
      Functor.associator E₁ J F)
    (dom₂ : E₂ ⋙ (U ⋙ Pap) ≅ E₂ ⋙ (J ⋙ F))
    (hd₂ : dom₂ = Functor.isoWhiskerLeft E₂ (Functor.isoWhiskerLeft U γ ≪≫ (Functor.associator U Pa F).symm) ≪≫
      (Functor.associator E₂ (U ⋙ Pa) F).symm ≪≫
      Functor.isoWhiskerRight ((eqToIso bu₂).symm ≪≫ b₂.symm ≪≫ (Functor.associator E₂ L₀ J).symm ≪≫
        Functor.isoWhiskerRight (Functor.isoWhiskerLeft E₂ σ ≪≫ Functor.rightUnitor E₂) J) F ≪≫
      Functor.associator E₂ J F)
    {x₁ : D₁} {x₂ : D₂} (f : E₁.obj x₁ ⟶ E₂.obj x₂)
    (hb : b₁.hom.app x₁ ≫ Bu.map f = (L₀ ⋙ J).map f ≫ b₂.hom.app x₂) :
    dom₁.hom.app x₁ ≫ (J ⋙ F).map f = (U ⋙ Pap).map f ≫ dom₂.hom.app x₂ := by
  subst hd₁ hd₂ hB
  have hinv : b₁.inv.app x₁ ≫ J.map (L₀.map f) = (U ⋙ Pa).map f ≫ b₂.inv.app x₂ :=
    inv_square b₁ b₂ f hb
  have nγ := γ.hom.naturality (U.map f)
  have nσ := σ.hom.naturality f
  simp only [Functor.comp_map, Functor.id_map] at nγ nσ
  simp only [eqToIso_refl, Iso.refl_symm, Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.rightUnitor_hom_app, Functor.comp_map, Category.id_comp, Category.comp_id, Category.assoc]
  rw [reassoc_of% nγ]
  congr 1
  simp only [← Functor.map_comp, Category.assoc]
  congr 1
  erw [Category.id_comp, Category.comp_id]
  rw [← nσ, Functor.map_comp, reassoc_of% hinv]

set_option backward.isDefEq.respectTransparency.types false in

/-- Cross naturality of the dominated comparison -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X P T S : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    (a : T ⟶ P) [IsProper a] (ha : LocallyProjective K a)
    (u : X ⟶ T) [IsOpenImmersion u] (H : IsPullback u (𝟙 X) a j) {D₁ D₂ : Type*} [Category* D₁]
    [Category* D₂] (E₁ : D₁ ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE₁ : LerayLevelDiagram E₁)
    (E₂ : D₂ ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE₂ : LerayLevelDiagram E₂)
    {x₁ : D₁} {x₂ : D₂} (f : E₁.obj x₁ ⟶ E₂.obj x₂) :
    (lerayDominatedNatIso j p a ha u H E₁ hE₁).hom.app x₁ ≫ (lerayShriekAb j p).map f =
      (lerayShriekAb u (a ≫ p)).map f ≫ (lerayDominatedNatIso j p a ha u H E₂ hE₂).hom.app x₂ := by
  have bu₀ : lerayShriekAb ((𝟙 X) ≫ u) a = lerayShriekAb u a := by simp only [Category.id_comp]
  have bu₁ : E₁ ⋙ lerayShriekAb ((𝟙 X) ≫ u) a = E₁ ⋙ lerayShriekAb u a := by simp only [Category.id_comp]
  have bu₂ : E₂ ⋙ lerayShriekAb ((𝟙 X) ≫ u) a = E₂ ⋙ lerayShriekAb u a := by simp only [Category.id_comp]
  exact dom_abstract (pullPlus (shriek u)) (derivedPush a) (derivedPush p) (derivedPush (a ≫ p))
    (pullPlus (shriek j)) (lerayShriekAb (𝟙 X) (𝟙 X)) (lerayShriekAb ((𝟙 X) ≫ u) a)
    (derivedPushCompositionNatIso a p) (WeilConjectures.PoincareDuality.TraceFK.shriekPushId X) bu₀ E₁ E₂
    (lerayOpenExchangeNatIso u (𝟙 X) a ha j H (𝟙 X) E₁ hE₁)
    (lerayOpenExchangeNatIso u (𝟙 X) a ha j H (𝟙 X) E₂ hE₂) bu₁ bu₂
    (lerayDominatedNatIso j p a ha u H E₁ hE₁) rfl (lerayDominatedNatIso j p a ha u H E₂ hE₂) rfl f
    (lerayOpenExchangeNatIso_crossNat u (𝟙 X) a ha j H (𝟙 X) E₁ hE₁ E₂ hE₂ f)

end WeilConjectures.Etale
end

end
