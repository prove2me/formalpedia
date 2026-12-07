-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_f
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:08:10.351459+00:00
-- url     : https://prove2.me/submissions/0ed9ec46-2859-411b-9133-f308ecd0561f

import Mathlib
import Definitions.hex_cd.hex_95.Def_WeilConjectures_CurveTrace_TwistRootPullbackComposition
import Definitions.hex_28.hex_33.Def_WeilConjectures_CurveTrace_MapComplexCompRefl

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_f`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb

variable {W X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (g : W ⟶ X) [IsIso g]

section Strict
variable {S T : Scheme.{0}} (u : S ⟶ T) [IsIso u]

/-- Components of the pulled-back sections map -/
theorem _root_.solution (F : SmallEtaleAbelianSheaf T) {H : SmallEtaleAbelianSheaf S}
    (a : (smallEtalePullback u).obj F ⟶ H) (q : ℤ) :
    (strictPullbackCoefficient u F a).hom.f q =
      (sectionsPullback u).app ((Normalized.extended T F).X q) ≫
        (CompactSupportModel.sectionsFunctor (X := S)).map ((pulledBaseChange u F).f q) ≫
        (CompactSupportModel.sectionsFunctor (X := S)).map
          ((extendMap ((Normalized.complexFunctor S).map a) ComplexShape.embeddingUpNat).f q) := by
  change (((NatTrans.mapHomologicalComplex (sectionsPullback u)
        (ComplexShape.up ℤ)).app (Normalized.extended T F) ≫
      ((Functor.mapHomologicalComplexCompIso
        (Iso.refl (smallEtalePullback u ⋙ CompactSupportModel.sectionsFunctor (X := S)))
        (ComplexShape.up ℤ)).app (Normalized.extended T F)).inv ≫
      ((CompactSupportModel.sectionsFunctor (X := S)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (mapExtendIso (smallEtalePullback u) (Normalized.complex T F)).hom ≫
      ((CompactSupportModel.sectionsFunctor (X := S)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (extendMap (normalizedComplexBaseChange u F) ComplexShape.embeddingUpNat)) ≫
      ((CompactSupportModel.sectionsFunctor (X := S)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (extendMap ((Normalized.complexFunctor S).map a) ComplexShape.embeddingUpNat)).f q = _
  erw [mapComplexComp_refl_inv, Category.id_comp]
  simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
    Functor.mapHomologicalComplex_map_f, Category.assoc, CategoryTheory.Functor.map_comp]

end Strict

end WeilConjectures.CurveTrace.Godement
end

end
