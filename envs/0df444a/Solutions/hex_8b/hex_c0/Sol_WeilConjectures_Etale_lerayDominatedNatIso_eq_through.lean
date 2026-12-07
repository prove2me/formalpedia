-- Prove2me | solution 1 for WeilConjectures.Etale.lerayDominatedNatIso_eq_through
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:26:02.312606+00:00
-- url     : https://prove2.me/submissions/53d797d4-59cd-4bb8-bbf3-739fdf542e0f

import Mathlib
import Definitions.hex_6f.hex_53.Def_WeilConjectures_Etale_LerayDominatedNatIsoEqThroughDefs
import Definitions.hex_5e.hex_37.Def_WeilConjectures_Etale_DominatedInnerIsoHeavy
import Definitions.hex_35.hex_fb.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNatHeavy
import Theorems.hex_c3.hex_f2.Thm_WeilConjectures_Etale_lerayThroughOpenIso_hom_app

attribute [local instance] WeilConjectures.Etale.ckdShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayDominatedNatIso_eq_through`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb)

open private WeilConjectures.PoincareDuality.TraceFK.shriekPushId from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.o3bc5gDefShriekLimits

set_option backward.isDefEq.respectTransparency.types false in
theorem shriekPushId_eq (X : Scheme.{0}) :
    WeilConjectures.PoincareDuality.TraceFK.shriekPushId X =
      Functor.isoWhiskerRight (shriekIdPlus X) (derivedPush (𝟙 X)) ≪≫ Functor.leftUnitor _ ≪≫
        pushIdPlus X :=
  rfl

variable {X P S X' P' S' : Scheme.{0}}
  {j : X ⟶ P}
  [IsOpenImmersion j]
  {p : P ⟶ S}
  {j' : X' ⟶ P'}
  [IsOpenImmersion j']

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayDominatedNatIso lerayOpenExchangeNatIso LerayLevelDiagram derivedPushCompositionNatIso)
open private WeilConjectures.PoincareDuality.TraceFK.shriekPushId from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

attribute [local instance] WeilConjectures.Etale.sq1bDefShriekLimits

set_option backward.isDefEq.respectTransparency.types false in

theorem lerayDominatedNatIso_eq {K : Type} [Field K] [PerfectField K] {X P T S : Scheme.{0}}
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) (a : T ⟶ P) [IsProper a]
    (ha : LocallyProjective K a) (u : X ⟶ T) [IsOpenImmersion u] (H : IsPullback u (𝟙 X) a j)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    lerayDominatedNatIso j p a ha u H E hE =
      Functor.isoWhiskerLeft E (Functor.isoWhiskerLeft (pullPlus (shriek u))
          (derivedPushCompositionNatIso a p) ≪≫
        (Functor.associator (pullPlus (shriek u)) (derivedPush a) (derivedPush p)).symm) ≪≫
      (Functor.associator E (lerayShriekAb u a) (derivedPush p)).symm ≪≫
      Functor.isoWhiskerRight (dominatedInnerIso j a ha u H E hE) (derivedPush p) ≪≫
      Functor.associator E (pullPlus (shriek j)) (derivedPush p) :=
  rfl

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb LerayLevelDiagram lerayDominatedNatIso)

open private WeilConjectures.PoincareDuality.TraceFK.shriekPushId from Definitions.hex_0a.hex_7f.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNat

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

open WeilConjectures.PoincareDuality.TraceFK (derivedPushCompositionNatIso lerayOpenExchangeNatIso)

private lemma dPC_eqToHom {P Q S : Scheme.{0}} (b : P ⟶ Q) (q : Q ⟶ S)
    {A A' : DerivedCategory.Plus (SmallEtaleAbelianSheaf P)} (e : A' = A)
    (h : (derivedPush q).obj ((derivedPush b).obj A') = (derivedPush q).obj ((derivedPush b).obj A))
    (h' : (derivedPush (b ≫ q)).obj A' = (derivedPush (b ≫ q)).obj A) :
    (derivedPushCompositionNatIso b q).hom.app A' ≫ eqToHom h =
      eqToHom h' ≫ (derivedPushCompositionNatIso b q).hom.app A := by
  subst e
  simp

private lemma close_abs {C : Type*} [Category* C] {P P' Q Q' R Z : C} (α : P ⟶ Q) (β : P' ⟶ Q')
    (e₁ : Q = Q') (e₂ : P = P') (f : Q' ⟶ R) (g : R ⟶ Z)
    (h : α ≫ eqToHom e₁ = eqToHom e₂ ≫ β) :
    α ≫ eqToHom e₁ ≫ f ≫ g = eqToHom e₂ ≫ (β ≫ f) ≫ g := by
  simp only [Category.assoc, reassoc_of% h]

private lemma shriek_obj_congr {X Z : Scheme.{0}} {h h' : X ⟶ Z} [IsOpenImmersion h] [IsOpenImmersion h']
    (e : h = h') (M : DerivedCategory.Plus (SmallEtaleAbelianSheaf X)) :
    (pullPlus (shriek h)).obj M = (pullPlus (shriek h')).obj M := by
  subst e; rfl

set_option backward.isDefEq.respectTransparency.types false in

/-- The dominated comparison on a trivial corner is the passage through the open subset -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] {X W Q S : Scheme.{0}}
    (u : X ⟶ W) [IsOpenImmersion u] (a : W ⟶ Q) [IsProper a] (ha : LocallyProjective K a)
    (k : X ⟶ Q) [IsOpenImmersion k] (H : IsPullback u (𝟙 X) a k) (q : Q ⟶ S)
    {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
    (hE : LerayLevelDiagram E) :
    lerayDominatedNatIso k q a ha u H E hE =
      eqToIso (by rw [lerayShriekAb_congr' (Category.id_comp u)]) ≪≫
        lerayThroughOpenIso u (𝟙 X) a ha k H (𝟙 X) q E hE ≪≫
        Functor.isoWhiskerLeft E
          (Functor.isoWhiskerRight
              (Functor.isoWhiskerRight (shriekIdPlus X) (derivedPush (𝟙 X)) ≪≫ Functor.leftUnitor _ ≪≫
                pushIdPlus X) (lerayShriekAb k q) ≪≫
            Functor.leftUnitor _) := by
  rw [lerayDominatedNatIso_eq, ← shriekPushId_eq]
  unfold dominatedInnerIso
  generalize WeilConjectures.PoincareDuality.TraceFK.shriekPushId X = ι
  refine Iso.ext (NatTrans.ext (funext fun x ↦ ?_))
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.leftUnitor_hom_app,
    Functor.rightUnitor_hom_app, Category.id_comp, Category.comp_id, eqToIso.hom, eqToIso.inv, eqToHom_app,
    lerayThroughOpenIso_hom_app, Functor.map_comp, eqToHom_map]
  erw [Category.id_comp, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
  exact close_abs _ _ _ _ _ _ (dPC_eqToHom a q (shriek_obj_congr (Category.id_comp u).symm (E.obj x)) _ _)

end WeilConjectures.Etale
end

end
