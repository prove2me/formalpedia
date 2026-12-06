-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Godement.Normalized.injectiveComparison_sections_quasiIso
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T14:54:35.147954+00:00
-- url     : https://prove2.me/submissions/b4014a0a-0e0f-4c2e-ba2b-c01a148abcf7

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_98.hex_d7.Def_WeilConjectures_CurveTrace_AcyclicComparisonNaturality
import Definitions.hex_23.hex_42.Def_WeilConjectures_CurveTrace_DerivedResolution
import Definitions.hex_53.hex_17.Def_WeilConjectures_CurveTrace_InjectiveNativeFactors
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_aa.hex_60.Def_WeilConjectures_CurveTrace_PerfectGodementInjectiveComparison
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_77.hex_0d.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerivedFactors
import Definitions.hex_64.hex_7e.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerivedNaturality
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Theorems.hex_75.hex_43.Thm_WeilConjectures_CurveTrace_DerivedResolution_viaResolutionPlusIso_compare_strict

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Godement.Normalized.injectiveComparison_sections_quasiIso`

SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XII, 3.4 (Godement resolution); The Stacks Project, Derived Categories, Lemma 13.16.7 (Leray's acyclicity lemma, Tag 015E). Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement.Normalized

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb normalizedNaturalityUnit DerivedResolution.injectiveComparisonUnit

variable (X : Scheme.{0}) (A : SmallEtaleAbelianSheaf X)

theorem injectiveComparison_native_square :
    (derivedGlobalSectionsIso X A).hom ≫
      DerivedCategory.Q.map
        ((CompactSupportModel.sectionsFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (injectiveComparison X A)) =
    (DerivedResolution.resolutionIso (CompactSupportModel.resolution A) CompactSupportModel.sectionsFunctor).hom := by
  rw [derivedGlobalSectionsIso_factor, DerivedResolution.resolutionIso_factor]
  exact DerivedResolution.viaResolutionPlusIso_compare_strict
    (plus X A) (DerivedResolution.injectivePlus (CompactSupportModel.resolution A))
    (augmentationPlus X A) (DerivedResolution.injectiveAugmentationPlus (CompactSupportModel.resolution A))
    (injectiveComparisonPlus X A) (injectiveComparison_augmentation X A) CompactSupportModel.sectionsFunctor

/-- **Godement against injective, after sections** (SGA 4 XII 3.4; Stacks 015E): the comparison map from the
Godement resolution to the injective resolution of `A` is a quasi-isomorphism after global sections, since both compute
`RΓ(X, A)`. -/
theorem _root_.solution :
    QuasiIso
      ((CompactSupportModel.sectionsFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (injectiveComparison X A)) := by
  haveI : IsIso ((derivedGlobalSectionsIso X A).hom ≫
      DerivedCategory.Q.map
        ((CompactSupportModel.sectionsFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (injectiveComparison X A))) := by
    rw [injectiveComparison_native_square]
    infer_instance
  haveI : IsIso (DerivedCategory.Q.map
      ((CompactSupportModel.sectionsFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (injectiveComparison X A))) :=
    IsIso.of_isIso_comp_left (derivedGlobalSectionsIso X A).hom _
  exact (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).1 inferInstance

end WeilConjectures.CurveTrace.Godement.Normalized
