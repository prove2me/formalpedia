-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_Contract_of_found_bab27f175852
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:33:48.065322+00:00
-- url     : https://prove2.me/submissions/69e7acf1-5beb-4f99-8d18-f208715dffb1

import Mathlib
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_eb.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_TableDegreeThreeBase
import Definitions.hex_6f.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_MixedDiscEqZeroOfMulVec
import Definitions.hex_1b.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_EqZeroOfEventuallyEval
import Definitions.hex_b4.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_LeviOfRealSmulRight
import Definitions.hex_77.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRatioAlgDep
import Definitions.hex_ac.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiProjPrimeImageZ
import Definitions.hex_e5.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_Contract
import Theorems.hex_b3.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Targets_Contract_pulledBackForms_topDensity_vanish_846f5ac6496b
import Theorems.hex_94.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Inter_contract_of_0d2639dec501


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GroundTheory.Heights₂.Heights.Inter
namespace GroundTheory.Heights₂.Heights.Targets
namespace Contract
theorem _root_.solution (hIm : ReciprocityTheory.ChartRestriction.G.AI.I4.ImageArithStatement)
    (hV : GroundTheory.Heights₂.Heights.Inter.ProjectivePointVertical.Statement) :
    ReciprocityTheory.ChartRestriction.G.AI.I4.ContractStatement :=
  contract_of hIm Contract.pulledBackForms_topDensity_vanish hV
end Contract
end GroundTheory.Heights₂.Heights.Targets
