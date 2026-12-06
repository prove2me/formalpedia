-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Godement.sectionsExtCohomologyEquiv_pullbackCoefficient
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T17:12:51.41827+00:00
-- url     : https://prove2.me/submissions/aaa4730d-ebe0-47b7-98f5-0130da6bb38c

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_4b.hex_13.Def_WeilConjectures_CurveTrace_PerfectCompactSupportDerived
import Definitions.hex_e5.hex_a8.Def_WeilConjectures_CurveTrace_PerfectGodementExtComparisonMap
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Theorems.hex_3a.hex_e5.Thm_WeilConjectures_CurveTrace_Godement_Normalized_sectionsExtCohomologyEquiv_coefficient
import Theorems.hex_84.hex_d2.Thm_WeilConjectures_CurveTrace_Godement_sectionsExtCohomologyEquiv_pullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Godement.sectionsExtCohomologyEquiv_pullbackCoefficient`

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

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  (A : SmallEtaleAbelianSheaf Y) {B : SmallEtaleAbelianSheaf X}
  (a : (smallEtalePullback f).obj A ⟶ B)

/-- The strict pullback of Godement sections with coefficient `a` induces `H^q(a)` after the pullback of Ext classes. -/
theorem _root_.solution (q : ℕ)
    (v : (Normalized.sections Y A).homology (q : ℤ)) :
    Normalized.sectionsExtCohomologyEquiv X B q
        (HomologicalComplex.homologyMap (strictPullbackCoefficient f A a).hom (q : ℤ) v) =
      Sheaf.H.map a q
        ((Ext.mk₀ (constIso f (AddCommGrpCat.of (ULift.{1} ℤ))).inv).comp
          ((Normalized.sectionsExtCohomologyEquiv Y A q v).mapExactFunctor
            (smallEtalePullback f)) (zero_add q)) := by
  change Normalized.sectionsExtCohomologyEquiv X B q
    (HomologicalComplex.homologyMap
      ((strictSectionsPullback f A).hom ≫
        (CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map
          (Normalized.plusCoefficientMap X a)).hom) (q : ℤ) v) = _
  rw [HomologicalComplex.homologyMap_comp]
  change Normalized.sectionsExtCohomologyEquiv X B q
    (HomologicalComplex.homologyMap
      (CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map
        (Normalized.plusCoefficientMap X a)).hom (q : ℤ)
      (HomologicalComplex.homologyMap (strictSectionsPullback f A).hom (q : ℤ) v)) = _
  rw [Normalized.sectionsExtCohomologyEquiv_coefficient,
    sectionsExtCohomologyEquiv_pullback]

end WeilConjectures.CurveTrace.Godement
