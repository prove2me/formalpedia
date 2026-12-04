-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_LineFibre_full_b95672234a2c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:31:39.661433+00:00
-- url     : https://prove2.me/submissions/f139dc74-1658-48ff-a5f9-8e5b3b1f035e

import Mathlib
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_fe.hex_02.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLinearQuotient
import Definitions.hex_46.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsHomogeneousOfIsMultiHomogOne
import Definitions.hex_c8.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_LineFibre
import Theorems.hex_8c.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_Inter_LineFibreBlocks_proof_0f0ca341fe70
import Theorems.hex_12.hex_91.Thm_P2M_GroundTheory_Heights__Heights_Inter_LinearQuotient_proof_dd81d538670d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
namespace LineFibre
theorem _root_.solution : ReciprocityTheory.ChartRestriction.G.AI.I4.LineFibreStatement := by
  intro F _ ι₀ _ Q J hQ hS hJ m
  exact GroundTheory.Heights₂.Heights.Inter.LineFibreBlocks.proof GroundTheory.Heights₂.Heights.Inter.LinearQuotient.proof
    F Unit (fun _ => ι₀) () Q J (fun _ => rfl) hQ hS hJ (fun _ => m)
end LineFibre
end GroundTheory.Heights₂.Heights.ForSecondHalf
