-- Prove2me | solution 1 for WeilConjectures.Etale.lerayDominatedNatIso_hom_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T15:57:08.64644+00:00
-- url     : https://prove2.me/submissions/4025e981-ed64-4e6c-bf1b-4ed03fbabaac

import Mathlib
import Definitions.hex_c7.hex_8e.Def_WeilConjectures_Etale_LerayDominatedNatIsoCocycleDefs
import Definitions.hex_5e.hex_37.Def_WeilConjectures_Etale_DominatedInnerIsoHeavy
import Definitions.hex_35.hex_fb.Def_WeilConjectures_PoincareDuality_TraceFKLerayDominatedNatHeavy

attribute [local instance] WeilConjectures.Etale.sq1ShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.lerayDominatedNatIso_hom_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayDominatedNatIso LerayLevelDiagram derivedPushCompositionNatIso)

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

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Homological
open WeilConjectures.TraceFormula.Additivity (LocallyProjective pullPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality.TraceFK (lerayShriekAb lerayDominatedNatIso LerayLevelDiagram derivedPushCompositionNatIso)


namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Lectures

variable {K : Type} [Field K] [PerfectField K] {X P T S : Scheme.{0}}
  (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) (a : T ⟶ P) [IsProper a] (ha : LocallyProjective K a)
  (u : X ⟶ T) [IsOpenImmersion u] (H : IsPullback u (𝟙 X) a j)
  {D : Type*} [Category* D] (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
  (hE : LerayLevelDiagram E)

/-- Components of the comparison along a dominating model -/
theorem _root_.solution (x : D) :
    (lerayDominatedNatIso j p a ha u H E hE).hom.app x =
      (derivedPushCompositionNatIso a p).hom.app ((pullPlus (shriek u)).obj (E.obj x)) ≫
        (derivedPush p).map ((dominatedInnerIso j a ha u H E hE).hom.app x) := by
  rw [lerayDominatedNatIso_eq]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Functor.isoWhiskerRight_hom,
    Functor.whiskerRight_app, Iso.symm_hom, Category.comp_id]
  exact congrArg _ (Category.id_comp _)

end Lectures

variable {K : Type}
  [Field K]
  [PerfectField K]
  {X P S T₁ T₃ : Scheme.{0}}
  (j : X ⟶ P)
  [IsOpenImmersion j]
  (p : P ⟶ S)
  (a₁ : T₁ ⟶ P)
  [IsProper a₁]
  (u₁ : X ⟶ T₁)
  [IsOpenImmersion u₁]
  (r : T₃ ⟶ T₁)
  [IsProper r]
  (u₃ : X ⟶ T₃)
  [IsOpenImmersion u₃]
  [IsProper (r ≫ a₁)]
  {D : Type*}
  [Category* D]
  (E : D ⥤ DerivedCategory.Plus (SmallEtaleAbelianSheaf X))
  (hE : LerayLevelDiagram E)

end WeilConjectures.Etale
end

end
