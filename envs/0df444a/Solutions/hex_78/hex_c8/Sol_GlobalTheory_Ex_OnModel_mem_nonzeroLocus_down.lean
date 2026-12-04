-- Prove2me | solution 1 for GlobalTheory.Ex.OnModel.mem_nonzeroLocus_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:09:03.862336+00:00
-- url     : https://prove2.me/submissions/86ea968d-18ed-4f90-81d8-e794ef64dcd2

import Mathlib
import Definitions.hex_dc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidificationPullbackCompatibleIso
import Definitions.hex_33.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionNonzeroClosedFibreGeneratesExpansionZeroStatement
import Definitions.hex_c9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisationGenericFibreCartesianToModelBundleStatement
import Definitions.hex_c9.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormalisedThetaConstantsPrimitiveIntegralOneUnitStatement
import Definitions.hex_18.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantsIntegralUnitOfClosedFibreNonvanish
import Theorems.hex_86.hex_e4.Thm_GlobalTheory_Ex_OnModel_mem_nonzeroLocus_pullTo
import Theorems.hex_6f.hex_fb.Thm_GlobalTheory_Ex_OnModel_comp_toBase
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
theorem _root_.solution (σ : LB.Sec (LPow G L (k : ℤ) (Over.mk (𝟙 S)))) {g : (Over.mk (𝟙 S) ⊗ G).left}
    (hg : g ∈ nonzeroLocus σ) : (snd (Over.mk (𝟙 S)) G).left g ∈ nonzeroLocus (down G σ) := by
  refine mem_nonzeroLocus_pullTo _ _ _ ?_
  have e := comp_toBase G (𝟙 _)
  rw [Category.id_comp] at e
  rw [← Scheme.Hom.comp_apply, e]
  exact hg
end GlobalTheory.Ex.OnModel
