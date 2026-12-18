-- Prove2me | solution 1 for P2M_GlobalTheory_USep_EvG_ThetaVal_fam_B_one_77395f514831
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T01:23:37.592108+00:00
-- url     : https://prove2.me/submissions/d74aa460-6006-4da1-949d-0783f1ee4ecd

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueScalar
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_82.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValMemOfCorrPull
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_74.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBaseWith
import Definitions.hex_37.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GsAppTopOfSection
import Definitions.hex_c3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFromBase
import Definitions.hex_1d.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionIsoOfGroupPullbackGeneric
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_a3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaGeneratorValuesScalarMulLocalUnit
import Theorems.hex_e9.hex_07.Thm_GlobalTheory_CoordToExt_c_zero
import Theorems.hex_7e.hex_41.Thm_GlobalTheory_Poinc_ThetaOne_c_zero
import Theorems.hex_e2.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TG_c_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep
open GlobalTheory.Poinc.ThetaOne GlobalTheory.Poinc.Sep GlobalTheory.UT GlobalTheory.FieldBaseChange
open GlobalTheory GlobalTheory.USep GlobalTheory.USep.EvG GlobalTheory.USep.EvG.ThetaVal
open GlobalTheory.USep.EvG
variable {V₁ : Type} [CommRing V₁] [IsDomain V₁]
namespace GlobalTheory.USep.EvG.ThetaVal
theorem _root_.solution (D : DegPre V₁) : D.famφB 0 1 = 𝟙 _ := by
  have h : padd D.P.A (𝟙 D.P.A) (toUnit D.P.A ≫ D.c 0) = 𝟙 D.P.A := by
    rw [GlobalTheory.Poinc.ThetaOne.c_zero D, MonObj.comp_one]
    exact mul_one (𝟙 D.P.A)
  show (padd D.P.A (𝟙 D.P.A) (toUnit _ ≫ D.c 0)).left = _
  rw [h]; rfl
end GlobalTheory.USep.EvG.ThetaVal
