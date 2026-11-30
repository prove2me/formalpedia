-- Prove2me | solution 1 for GlobalTheory.UU.ExpExt.gs_scal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:16:57.846329+00:00
-- url     : https://prove2.me/submissions/de3ad0c5-8c77-4ecd-b8f8-bbcaf6b7b360

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_b9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsAffineHomOfIsPullbackSpecMap
import Definitions.hex_e6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPullSecSval
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalSecComb
import Definitions.hex_12.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFOfExpT
import Definitions.hex_5b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpansionSectionLineBundlePowerStatement
import Definitions.hex_f1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombBijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.ExpExt
namespace GlobalTheory.UU.ExpExt
theorem _root_.solution {W F : Type} [CommRing W] [CommRing F] {Y Z : Scheme.{0}} (r : Z ⟶ Y) (z : Z)
    (p : Y ⟶ Spec (.of F)) (φ : Spec (.of F) ⟶ Spec (.of W)) (w : W) :
    gs r z ⊤ (scal p ((Scheme.ΓSpecIso (.of F)).hom.hom (φ.appTop.hom (cst w)))) = gs (r ≫ p ≫ φ) z ⊤ (cst w) := by
  have e : scal p ((Scheme.ΓSpecIso (.of F)).hom.hom (φ.appTop.hom (cst w))) = (p ≫ φ).appTop.hom (cst w) := by
    rw [scal, Iso.hom_inv_id_apply]; rfl
  rw [e]
  exact gs_pull r (p ≫ φ) z ⊤ trivial _
end GlobalTheory.UU.ExpExt
