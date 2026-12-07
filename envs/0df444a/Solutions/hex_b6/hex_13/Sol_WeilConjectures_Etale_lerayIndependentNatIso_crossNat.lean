-- Prove2me | solution 1 for WeilConjectures.Etale.lerayIndependentNatIso_crossNat
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:26:04.525843+00:00
-- url     : https://prove2.me/submissions/ac08421c-1cc0-45a8-a634-512c01c1ab53

import Mathlib
import Definitions.hex_e6.hex_fe.Def_WeilConjectures_PoincareDuality_TraceFKLerayIndependentNatHeavy
import Theorems.hex_86.hex_a7.Thm_WeilConjectures_Etale_lerayDominatedNatIso_crossNat

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayIndependentNatIso_crossNat`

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
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayDominatedNatIso LerayLevelDiagram lerayIndependentNatIso lerayCompactificationGraph)

open private WeilConjectures.PoincareDuality.TraceFK.graph_rightSquare_of_id from Definitions.hex_37.hex_f1.Def_WeilConjectures_PoincareDuality_TraceFKLerayIndependentNat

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

private theorem ind_abstract {D₁ D₂ C₀ N : Type*} [Category* D₁] [Category* D₂] [Category* C₀] [Category* N]
    (Fj Fa Fb Fk : C₀ ⥤ N) (hG : Fa = Fb) (E₁ : D₁ ⥤ C₀) (E₂ : D₂ ⥤ C₀)
    (a₁ : E₁ ⋙ Fa ≅ E₁ ⋙ Fj) (a₂ : E₂ ⋙ Fa ≅ E₂ ⋙ Fj) (b₁ : E₁ ⋙ Fb ≅ E₁ ⋙ Fk) (b₂ : E₂ ⋙ Fb ≅ E₂ ⋙ Fk)
    (hG₁ : E₁ ⋙ Fa = E₁ ⋙ Fb) (hG₂ : E₂ ⋙ Fa = E₂ ⋙ Fb)
    (ind₁ : E₁ ⋙ Fj ≅ E₁ ⋙ Fk) (hi₁ : ind₁ = a₁.symm ≪≫ eqToIso hG₁ ≪≫ b₁)
    (ind₂ : E₂ ⋙ Fj ≅ E₂ ⋙ Fk) (hi₂ : ind₂ = a₂.symm ≪≫ eqToIso hG₂ ≪≫ b₂)
    {x₁ : D₁} {x₂ : D₂} (f : E₁.obj x₁ ⟶ E₂.obj x₂)
    (ha : a₁.hom.app x₁ ≫ Fj.map f = Fa.map f ≫ a₂.hom.app x₂)
    (hb : b₁.hom.app x₁ ≫ Fk.map f = Fb.map f ≫ b₂.hom.app x₂) :
    ind₁.hom.app x₁ ≫ Fk.map f = Fj.map f ≫ ind₂.hom.app x₂ := by
  subst hi₁ hi₂
  have ht := eqToIso_square hG hG₁ hG₂ f
  have hinv := inv_square a₁ a₂ f ha
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
  rw [hb, reassoc_of% ht, reassoc_of% hinv]

set_option backward.isDefEq.respectTransparency.types false in

/-- Cross naturality of the change-of-model isomorphism -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X P Q S : Scheme.{0}}
    (w : S ⟶ Spec (.of K))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsProper p]
    (k : X ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ S) [IsProper q]
    [LocallyOfFiniteType (p ≫ w)] [LocallyOfFiniteType (q ≫ w)]
    [TopologicalSpace.NoetherianSpace X]
    (hp : LocallyProjective K p) (hq : LocallyProjective K q) (h : j ≫ p = k ≫ q)
    {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    (E₁ : D₁ ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE₁ : LerayLevelDiagram E₁)
    (E₂ : D₂ ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) (hE₂ : LerayLevelDiagram E₂)
    {x₁ : D₁} {x₂ : D₂} (f : E₁.obj x₁ ⟶ E₂.obj x₂) :
    (lerayIndependentNatIso w j p k q hp hq h E₁ hE₁).hom.app x₁ ≫ (lerayShriekAb k q).map f =
      (lerayShriekAb j p).map f ≫ (lerayIndependentNatIso w j p k q hp hq h E₂ hE₂).hom.app x₂ := by
  have h' : j ≫ p = ((𝟙 X) ≫ k) ≫ q := by simpa only [Category.id_comp] using h
  let G := lerayCompactificationGraph w j p k q (𝟙 X) hp hq h'
  have hG : lerayShriekAb G.u (G.a ≫ p) = lerayShriekAb G.u (G.b ≫ q) := by rw [G.overBase]
  have hG₁ : E₁ ⋙ lerayShriekAb G.u (G.a ≫ p) = E₁ ⋙ lerayShriekAb G.u (G.b ≫ q) := by rw [G.overBase]
  have hG₂ : E₂ ⋙ lerayShriekAb G.u (G.a ≫ p) = E₂ ⋙ lerayShriekAb G.u (G.b ≫ q) := by rw [G.overBase]
  exact ind_abstract (lerayShriekAb j p) (lerayShriekAb G.u (G.a ≫ p)) (lerayShriekAb G.u (G.b ≫ q))
    (lerayShriekAb k q) hG E₁ E₂
    (lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare E₁ hE₁)
    (lerayDominatedNatIso j p G.a G.leftProjective G.u G.leftSquare E₂ hE₂)
    (lerayDominatedNatIso k q G.b G.rightProjective G.u (WeilConjectures.PoincareDuality.TraceFK.graph_rightSquare_of_id w j p k q hp hq h') E₁ hE₁)
    (lerayDominatedNatIso k q G.b G.rightProjective G.u (WeilConjectures.PoincareDuality.TraceFK.graph_rightSquare_of_id w j p k q hp hq h') E₂ hE₂)
    hG₁ hG₂ (lerayIndependentNatIso w j p k q hp hq h E₁ hE₁) rfl
    (lerayIndependentNatIso w j p k q hp hq h E₂ hE₂) rfl f
    (lerayDominatedNatIso_crossNat j p G.a G.leftProjective G.u G.leftSquare E₁ hE₁ E₂ hE₂ f)
    (lerayDominatedNatIso_crossNat k q G.b G.rightProjective G.u (WeilConjectures.PoincareDuality.TraceFK.graph_rightSquare_of_id w j p k q hp hq h')
      E₁ hE₁ E₂ hE₂ f)

end WeilConjectures.Etale
end

end
