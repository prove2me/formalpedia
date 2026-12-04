-- Prove2me | solution 1 for GlobalTheory.Ex.OnModel.snd_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:55:07.448702+00:00
-- url     : https://prove2.me/submissions/cb4929be-a76a-4a5f-bc22-ca61cd3223fd

import Mathlib
import Definitions.hex_dc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidificationPullbackCompatibleIso
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionNonzeroClosedFibreGeneratesExpansionZeroStatement
import Definitions.hex_c9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisationGenericFibreCartesianToModelBundleStatement
import Definitions.hex_c9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormalisedThetaConstantsPrimitiveIntegralOneUnitStatement
import Definitions.hex_18.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantsIntegralUnitOfClosedFibreNonvanish
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.ThetaPtMove GlobalTheory.ConstFam
open GlobalTheory.Ex.OneGen GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.OnModel
variable {S : Scheme.{0}} (G : Over S)
namespace GlobalTheory.Ex.OnModel
theorem _root_.solution : (snd (Over.mk (𝟙 S)) G).left ≫ G.hom = (fst (Over.mk (𝟙 S)) G).left :=
  (pullback.condition (f := 𝟙 S) (g := G.hom)).symm.trans (Category.comp_id _)
end GlobalTheory.Ex.OnModel
