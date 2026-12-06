-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Godement.sectionsExtCohomologyEquiv_pullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T17:07:12.974974+00:00
-- url     : https://prove2.me/submissions/6bbac8dd-83ed-4cea-8a77-63019f8b5a22

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_6f.hex_e8.Def_WeilConjectures_CurveTrace_PerfectCompactSupportModel
import Definitions.hex_e5.hex_a8.Def_WeilConjectures_CurveTrace_PerfectGodementExtComparisonMap
import Definitions.hex_dd.hex_0e.Def_WeilConjectures_CurveTrace_PerfectGodementExtPullbackHomotopy
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_d6.hex_42.Def_WeilConjectures_CurveTrace_PerfectInjectiveSectionsPullback
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Theorems.hex_71.hex_aa.Thm_WeilConjectures_CurveTrace_Godement_injectiveHomPullback_cohomology

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Godement.sectionsExtCohomologyEquiv_pullback`

SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the sheaf and in the site when the families of points are, pp. 211-213 of the PDF. Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes
it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

noncomputable section
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] pullbackCocyclePreservesInjectives WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (A : SmallEtaleAbelianSheaf Y)

set_option maxHeartbeats 600000 in
/-- The strict pullback of Godement sections induces, on cohomology, the pullback of Ext classes. -/
theorem _root_.solution (q : ℕ)
    (v : (Normalized.sections Y A).homology (q : ℤ)) :
    Normalized.sectionsExtCohomologyEquiv X ((smallEtalePullback f).obj A) q
        (HomologicalComplex.homologyMap (strictSectionsPullback f A).hom (q : ℤ) v) =
      (Ext.mk₀ (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv).comp
        ((Normalized.sectionsExtCohomologyEquiv Y A q v).mapExactFunctor
          (smallEtalePullback f)) (zero_add q) := by
  have h := (extComparison_pullback_homotopy f A).homologyMap_eq (q : ℤ)
  simp only [HomologicalComplex.homologyMap_comp] at h
  have hv := ConcreteCategory.congr_hom h v
  change CompactSupportModel.globalCohomologyEquiv ((smallEtalePullback f).obj A) q
      (HomologicalComplex.homologyMap (Normalized.extComparisonMap X ((smallEtalePullback f).obj A))
        (q : ℤ) (HomologicalComplex.homologyMap (strictSectionsPullback f A).hom (q : ℤ) v)) = _
  exact (congrArg (CompactSupportModel.globalCohomologyEquiv ((smallEtalePullback f).obj A) q) hv).trans
    (injectiveHomPullback_cohomology f A q
      (HomologicalComplex.homologyMap (Normalized.extComparisonMap Y A) (q : ℤ) v))

end WeilConjectures.CurveTrace.Godement
