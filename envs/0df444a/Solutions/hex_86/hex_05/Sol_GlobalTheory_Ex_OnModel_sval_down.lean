-- Prove2me | solution 1 for GlobalTheory.Ex.OnModel.sval_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:36:53.886048+00:00
-- url     : https://prove2.me/submissions/add94652-27a5-4f9b-9f94-b6e316fb84d1

import Mathlib
import Definitions.hex_dc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidificationPullbackCompatibleIso
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionNonzeroClosedFibreGeneratesExpansionZeroStatement
import Definitions.hex_c9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisationGenericFibreCartesianToModelBundleStatement
import Definitions.hex_c9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormalisedThetaConstantsPrimitiveIntegralOneUnitStatement
import Definitions.hex_18.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantsIntegralUnitOfClosedFibreNonvanish
import Theorems.hex_6f.hex_fb.Thm_GlobalTheory_Ex_OnModel_comp_toBase
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a5.hex_ff.Thm_GlobalTheory_VVRank_sval_pullTo
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
variable [GrpObj G] {L : LB G.left} {k : ℕ}
namespace GlobalTheory.Ex.OnModel
theorem _root_.solution (σ : LB.Sec (LPow G L (k : ℤ) (Over.mk (𝟙 S)))) {Z : Scheme.{0}} (r : Z ⟶ (Over.mk (𝟙 S) ⊗ G).left)
    (z : Z) {J} (hJ : Good L z J) :
    sval (down G σ) (r ≫ (snd (Over.mk (𝟙 S)) G).left) z J = VVRank.sv G σ r z J := by
  refine (VVRank.sval_pullTo _ _ _ _ z hJ).trans ?_
  rw [comp_toBase]
end GlobalTheory.Ex.OnModel
