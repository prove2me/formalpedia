-- Prove2me | solution 1 for WeilConjectures.CurveTrace.Godement.sectionsExtCohomologyEquiv_constantPullback
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-05T17:47:24.038226+00:00
-- url     : https://prove2.me/submissions/4faa5574-0e8e-4a03-85e9-442d6f05caf4

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_ac.hex_b7.Def_WeilConjectures_CurveTrace_PerfectEtalePullbackExtCocycle
import Definitions.hex_e5.hex_a8.Def_WeilConjectures_CurveTrace_PerfectGodementExtComparisonMap
import Definitions.hex_a3.hex_0d.Def_WeilConjectures_CurveTrace_PerfectGodementStrictCoefficientSquare
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived
import Definitions.hex_0f.hex_d7.Def_WeilConjectures_Etale_P1BaseChangeStalk
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Theorems.hex_70.hex_ab.Thm_WeilConjectures_CurveTrace_Godement_sectionsExtCohomologyEquiv_pullbackCoefficient

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.Godement.sectionsExtCohomologyEquiv_constantPullback`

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

/-- The strict pullback of Godement sections of a constant sheaf induces the pullback on cohomology. -/
theorem _root_.solution (C : Ab.{1}) (q : ℕ)
    (v : (Normalized.sections Y (const Y C)).homology (q : ℤ)) :
    Normalized.sectionsExtCohomologyEquiv X (const X C) q
        (HomologicalComplex.homologyMap
          (strictPullbackCoefficient f (const Y C) (constIso f C).hom).hom (q : ℤ) v) =
      pullbackH f C q (Normalized.sectionsExtCohomologyEquiv Y (const Y C) q v) := by
  rw [sectionsExtCohomologyEquiv_pullbackCoefficient]
  simp only [pullbackH, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Sheaf.H.map_apply,
    Ext.comp_assoc_of_third_deg_zero]

end WeilConjectures.CurveTrace.Godement
