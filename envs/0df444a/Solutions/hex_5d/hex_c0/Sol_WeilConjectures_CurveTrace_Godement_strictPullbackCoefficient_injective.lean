-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_injective
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T03:08:11.733519+00:00
-- url     : https://prove2.me/submissions/51b11a52-6e22-4a75-bad9-3f2e71fc7f7f

import Mathlib
import Definitions.hex_0b.hex_34.Def_WeilConjectures_CurveTrace_TwistRootFinitePushPullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Godement.strictPullbackCoefficient_injective`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

attribute [local instance] WeilConjectures.CurveTrace.Godement.injectivePlusSectionsUnit WeilConjectures.CurveTrace.Godement.normalizedPlusSectionsUnit

set_option Elab.async false

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace WeilConjectures.CurveTrace.Godement
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb

variable {X Y : Scheme.{0}} (u : X ⟶ Y) [IsIso u]

/-- The pulled-back sections map agrees with the injective comparison -/
theorem _root_.solution {A : SmallEtaleAbelianSheaf Y} {H : SmallEtaleAbelianSheaf X}
    (θ : (smallEtalePullback u).obj A ⟶ H) :
    DerivedCategory.Q.map ((strictPullbackCoefficient u A θ).hom ≫
      ((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).map
        (Normalized.injectiveComparison X H)) =
    DerivedCategory.Q.map
      (((CompactSupportModel.sectionsFunctor (X := Y)).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (Normalized.injectiveComparison Y A) ≫ injectiveSectionsPullback u A ≫
        ((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (injectiveCoefficientMap (CompactSupportModel.resolution ((smallEtalePullback u).obj A))
            (CompactSupportModel.resolution H) θ)) := by
  have h1 := DerivedCategory.Q_map_eq_of_homotopy (C := Ab.{1})
    ((CompactSupportModel.sectionsFunctor (X := X)).mapHomotopy
      (Normalized.injectiveComparison_coefficient_homotopy X θ))
  have h2 := DerivedCategory.Q_map_eq_of_homotopy (C := Ab.{1})
    (injectiveComparison_sections_pullback_homotopy u A)
  have e : (strictPullbackCoefficient u A θ).hom = (strictSectionsPullback u A).hom ≫
      ((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (Normalized.plusCoefficientMap X θ).hom := rfl
  rw [e]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc] at h1 h2 ⊢
  rw [h1, ← Category.assoc, h2, Category.assoc]

end WeilConjectures.CurveTrace.Godement

namespace WeilConjectures.CurveTrace.ParallelComponents.Comparison

variable {X Y : Scheme.{0}}
  (f : Y ⟶ X)
  [IsFinite f]
  (F H : SmallEtaleAbelianSheaf Y)

end WeilConjectures.CurveTrace.ParallelComponents.Comparison
end

end
