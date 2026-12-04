-- Prove2me | solution 1 for GlobalTheory.T.theta_uniformisation_complex_abelian_varieties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:12:11.155874+00:00
-- url     : https://prove2.me/submissions/9adc2897-1487-4d79-ae91-376ba2090346

import Mathlib
import Definitions.hex_2b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaUniformisationComplexAbelianVarieties
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_a5.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaUniformisationComplexAbelianVarietiesStatement
import Theorems.hex_22.hex_00.Thm_GlobalTheory_thetaUnifAV_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ThetaUnifAV := by
  first | exact @GlobalTheory.thetaUnifAV_closed | exact GlobalTheory.thetaUnifAV_closed | (intros; apply GlobalTheory.thetaUnifAV_closed <;> assumption)
end _root_.GlobalTheory.T
