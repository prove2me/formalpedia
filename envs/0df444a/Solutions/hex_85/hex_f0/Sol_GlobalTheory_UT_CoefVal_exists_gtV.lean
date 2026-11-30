-- Prove2me | solution 1 for GlobalTheory.UT.CoefVal.exists_gtV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:30:20.083043+00:00
-- url     : https://prove2.me/submissions/f3efb9c3-171e-4111-91f5-aed11a6d834c

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_8d.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenV
import Definitions.hex_6e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FiniteSublevel
import Definitions.hex_82.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsTorusPointsFramesFamilyTerms
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_UT_CoefVal_sep
import Theorems.hex_5d.hex_a8.Thm_GlobalTheory_UT_CoefVal_exists_genV_gt
import Theorems.hex_9b.hex_47.Thm_GlobalTheory_UT_CoefVal_add_of_cub
import Theorems.hex_fd.hex_bf.Thm_GlobalTheory_UT_CoefVal_genV_unique
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_4f.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gt_mul
import Theorems.hex_52.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_gt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.CoefVal
open TWM TWO CoefBasic
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V} {hϖ : Irreducible ϖ}
  {D : DegData V (maximalIdeal V)}
  {F : Type} [Field F] [Algebra (FractionRing V) F] {v : AddValuation F (WithTop ℚ)} {hv : ValOver ϖ F v}
namespace GlobalTheory.UT.CoefVal
theorem _root_.solution (g : GtPtF D.toPre F) : ∃! l : D.toPre.X →+ ℚ, GtV hϖ hv g l := by
  have := sep D
  choose l hl using exists_genV_gt (hϖ := hϖ) (hv := hv) g
  refine ⟨AddMonoidHom.mk' l fun χ χ' => add_of_cub (x := cP D.toPre _ χ) (x' := cP D.toPre _ χ') (y := g.b)
    (hl χ) (hl χ') (hl (χ + χ')) (fun U _ h => ?_) (fun z J hJ => ?_), hl,
    fun l' hl' => AddMonoidHom.ext fun χ => genV_unique D.toPre.P.isLB (hl' χ) (hl χ)⟩
  · rw [prod_gt, prod_gt, prod_gt, cPoint_add]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  · have e := gt_mul (𝟙 (TF (R := V) F)) hJ g χ χ'
    rwa [Category.id_comp, Over.id_left] at e
end GlobalTheory.UT.CoefVal
