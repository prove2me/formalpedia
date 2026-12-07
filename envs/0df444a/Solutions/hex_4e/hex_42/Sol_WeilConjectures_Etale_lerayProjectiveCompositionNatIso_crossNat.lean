-- Prove2me | solution 1 for WeilConjectures.Etale.lerayProjectiveCompositionNatIso_crossNat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:51:54.449153+00:00
-- url     : https://prove2.me/submissions/54809ce8-042c-4104-93ab-394e4162e7d7

import Mathlib
import Theorems.hex_86.hex_a7.Thm_WeilConjectures_Etale_lerayDominatedNatIso_crossNat
import Theorems.hex_b6.hex_13.Thm_WeilConjectures_Etale_lerayIndependentNatIso_crossNat
import Theorems.hex_3a.hex_03.Thm_WeilConjectures_Etale_lerayThroughOpenNatIso_crossNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayProjectiveCompositionNatIso_crossNat`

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
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayDominatedNatIso LerayLevelDiagram lerayIndependentNatIso lerayCompactificationGraph lerayProjectiveCompositionNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso from Definitions.hex_6f.hex_5f.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNatHeavy
open private WeilConjectures.PoincareDuality.TraceFK.lerayShriekAb_congr from Definitions.hex_1c.hex_da.Def_WeilConjectures_PoincareDuality_TraceFKLerayProjectiveCompositionNat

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

private theorem eqToIso_square {E₁ : D₁ ⥤ C} {E₂ : D₂ ⥤ C} {F G : C ⥤ A} (h : F = G)
    (h₁ : E₁ ⋙ F = E₁ ⋙ G) (h₂ : E₂ ⋙ F = E₂ ⋙ G) {x₁ : D₁} {x₂ : D₂} (f : E₁.obj x₁ ⟶ E₂.obj x₂) :
    (eqToIso h₁).hom.app x₁ ≫ G.map f = F.map f ≫ (eqToIso h₂).hom.app x₂ := by
  subst h
  simp only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end Abstract

private theorem comp_abstract {D₁ D₂ C₀ M C : Type*} [Category* D₁] [Category* D₂] [Category* C₀]
    [Category* M] [Category* C] (E₁ : D₁ ⥤ C₀) (E₂ : D₂ ⥤ C₀) (A : M ⥤ C)
    {Aj Au Avt : C₀ ⥤ C} {Avs Air : C₀ ⥤ M}
    (c₁ : E₁ ⋙ Aj ≅ E₁ ⋙ Air ⋙ A) (c₂ : E₂ ⋙ Aj ≅ E₂ ⋙ Air ⋙ A)
    (e₁₁ : E₁ ⋙ Au ≅ E₁ ⋙ Aj) (e₁₂ : E₂ ⋙ Au ≅ E₂ ⋙ Aj)
    (hu₁ : E₁ ⋙ Avt = E₁ ⋙ Au) (hu₂ : E₂ ⋙ Avt = E₂ ⋙ Au)
    (e₂₁ : E₁ ⋙ Avt ≅ E₁ ⋙ Avs ⋙ A) (e₂₂ : E₂ ⋙ Avt ≅ E₂ ⋙ Avs ⋙ A)
    (e₃₁ : E₁ ⋙ Avs ≅ E₁ ⋙ Air) (e₃₂ : E₂ ⋙ Avs ≅ E₂ ⋙ Air)
    (hc₁ : c₁ = e₁₁.symm ≪≫ (eqToIso hu₁).symm ≪≫ e₂₁ ≪≫ (Functor.associator E₁ Avs A).symm ≪≫
      Functor.isoWhiskerRight e₃₁ A ≪≫ Functor.associator E₁ Air A)
    (hc₂ : c₂ = e₁₂.symm ≪≫ (eqToIso hu₂).symm ≪≫ e₂₂ ≪≫ (Functor.associator E₂ Avs A).symm ≪≫
      Functor.isoWhiskerRight e₃₂ A ≪≫ Functor.associator E₂ Air A)
    (hA : Avt = Au) {x₁ : D₁} {x₂ : D₂} (f : E₁.obj x₁ ⟶ E₂.obj x₂)
    (g1 : e₁₁.hom.app x₁ ≫ Aj.map f = Au.map f ≫ e₁₂.hom.app x₂)
    (g2 : e₂₁.hom.app x₁ ≫ (Avs ⋙ A).map f = Avt.map f ≫ e₂₂.hom.app x₂)
    (g3 : e₃₁.hom.app x₁ ≫ Air.map f = Avs.map f ≫ e₃₂.hom.app x₂) :
    c₁.hom.app x₁ ≫ (Air ⋙ A).map f = Aj.map f ≫ c₂.hom.app x₂ := by
  subst hc₁ hc₂
  have gt : (eqToIso hu₁).inv.app x₁ ≫ Avt.map f = Au.map f ≫ (eqToIso hu₂).inv.app x₂ :=
    inv_square (eqToIso hu₁) (eqToIso hu₂) f (eqToIso_square hA hu₁ hu₂ f)
  have hinv := inv_square e₁₁ e₁₂ f g1
  have g3' : A.map (e₃₁.hom.app x₁) ≫ A.map (Air.map f) = A.map (Avs.map f) ≫ A.map (e₃₂.hom.app x₂) := by
    rw [← Functor.map_comp, g3, Functor.map_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.associator_hom_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Functor.comp_map,
    Category.assoc]
  erw [Category.id_comp, Category.id_comp, Category.comp_id]
  rw [g3', reassoc_of% g2, reassoc_of% gt, reassoc_of% hinv]
  erw [Category.id_comp]

set_option backward.isDefEq.respectTransparency.types false in

/-- Cross naturality of the Leray composition isomorphism -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K]
    {X Y S P Q M : Scheme.{0}} (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    (i : X ⟶ M) [IsOpenImmersion i] (r : M ⟶ Y) [IsProper r]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (h : j ≫ p = ((i ≫ r) ≫ k) ≫ q) {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    (E₁ : D₁ ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE₁ : LerayLevelDiagram E₁)
    (E₂ : D₂ ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE₂ : LerayLevelDiagram E₂)
    {x₁ : D₁} {x₂ : D₂} (f : E₁.obj x₁ ⟶ E₂.obj x₂) :
    (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E₁ hE₁).hom.app x₁ ≫
        (lerayShriekAb i r ⋙ lerayShriekAb k q).map f =
      (lerayShriekAb j p).map f ≫ (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E₂ hE₂).hom.app x₂ := by
  let G := lerayCompactificationGraph w j p k q (i ≫ r) hp hq h
  have : IsOpenImmersion G.exists_open_model.choose := G.exists_open_model.choose_spec.1
  have h₁ : G.exists_open_model.choose ≫ pullback.fst G.b k = G.u := G.exists_open_model.choose_spec.2.1
  have h₂ : G.exists_open_model.choose ≫ pullback.snd G.b k = i ≫ r := G.exists_open_model.choose_spec.2.2
  have : LocallyOfFiniteType (k ≫ (q ≫ w)) := inferInstance
  have : LocallyOfFiniteType (r ≫ (k ≫ (q ≫ w))) := inferInstance
  have : IsProper (pullback.snd G.b k) := MorphismProperty.pullback_snd _ _ inferInstance
  have hs : LocallyProjective K (pullback.snd G.b k) := by
    have e := WeilConjectures.TraceFormula.Glue.locallyProjective_comp_closed (pullbackSymmetry G.b k).hom
      (WeilConjectures.TraceFormula.Glue.locallyProjective_pullback_fst k G.b (q ≫ w) G.rightProjective)
    simpa only [pullbackSymmetry_hom_comp_fst] using e
  have : LocallyOfFiniteType (pullback.snd G.b k ≫ (k ≫ (q ≫ w))) := inferInstance
  have hA : lerayShriekAb (G.exists_open_model.choose ≫ pullback.fst G.b k) (G.b ≫ q) =
      lerayShriekAb G.u (G.a ≫ p) := by
    rw [WeilConjectures.PoincareDuality.TraceFK.lerayShriekAb_congr h₁, G.overBase]
  have hu₁ : E₁ ⋙ lerayShriekAb (G.exists_open_model.choose ≫ pullback.fst G.b k) (G.b ≫ q) =
      E₁ ⋙ lerayShriekAb G.u (G.a ≫ p) := by rw [hA]
  have hu₂ : E₂ ⋙ lerayShriekAb (G.exists_open_model.choose ≫ pullback.fst G.b k) (G.b ≫ q) =
      E₂ ⋙ lerayShriekAb G.u (G.a ≫ p) := by rw [hA]
  exact comp_abstract E₁ E₂ (lerayShriekAb k q)
    (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E₁ hE₁)
    (lerayProjectiveCompositionNatIso w j p k q i r hp hq hr h E₂ hE₂)
    (lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare E₁ hE₁)
    (lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare E₂ hE₂) hu₁ hu₂
    (WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso (pullback.fst G.b k) (pullback.snd G.b k)
      G.b G.rightProjective k (IsPullback.of_hasPullback G.b k) G.exists_open_model.choose q E₁ hE₁)
    (WeilConjectures.PoincareDuality.TraceFK.lerayThroughOpenNatIso (pullback.fst G.b k) (pullback.snd G.b k)
      G.b G.rightProjective k (IsPullback.of_hasPullback G.b k) G.exists_open_model.choose q E₂ hE₂)
    (lerayIndependentNatIso (k ≫ (q ≫ w)) G.exists_open_model.choose (pullback.snd G.b k) i r hs hr h₂ E₁ hE₁)
    (lerayIndependentNatIso (k ≫ (q ≫ w)) G.exists_open_model.choose (pullback.snd G.b k) i r hs hr h₂ E₂ hE₂)
    rfl rfl hA f
    (lerayDominatedNatIso_crossNat j p G.a G.leftProjective G.u G.leftSquare E₁ hE₁ E₂ hE₂ f)
    (lerayThroughOpenNatIso_crossNat (pullback.fst G.b k) (pullback.snd G.b k) G.b G.rightProjective k
      (IsPullback.of_hasPullback G.b k) G.exists_open_model.choose q E₁ hE₁ E₂ hE₂ f)
    (lerayIndependentNatIso_crossNat (k ≫ (q ≫ w)) G.exists_open_model.choose (pullback.snd G.b k) i r hs hr h₂
      E₁ hE₁ E₂ hE₂ f)

end WeilConjectures.Etale
end

end
