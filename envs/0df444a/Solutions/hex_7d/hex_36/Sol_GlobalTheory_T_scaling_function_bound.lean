-- Prove2me | solution 1 for GlobalTheory.T.scaling_function_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:49:06.762913+00:00
-- url     : https://prove2.me/submissions/a4c94cdf-b4c9-410f-83b7-2678f619e731

import Mathlib
import Definitions.hex_a3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalingFunctionBound
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_15.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalingFunctionBoundStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_9c.hex_d6.Thm_GlobalTheory_BigTop_Fun_existsIntegralMultiple
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.BigTop.Fun.Scale := by
  first | exact @GlobalTheory.BigTop.Fun.existsIntegralMultiple | exact GlobalTheory.BigTop.Fun.existsIntegralMultiple | (intros; apply GlobalTheory.BigTop.Fun.existsIntegralMultiple <;> assumption)
end _root_.GlobalTheory.T
