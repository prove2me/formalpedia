-- Prove2me | solution 1 for Formalism.L2.Th1.B.cubeE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:37:29.708661+00:00
-- url     : https://prove2.me/submissions/4df9c25d-92e7-44e1-ac1e-fe849b0f5663

import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_c7.hex_bf.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_ConstantCoeffQuotientXSq
import Definitions.hex_87.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_AtVariableWeierstrassDerivative
import Definitions.hex_27.hex_43.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_DivLaw
import Definitions.hex_5a.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_CocycleDiffExpEquiv
import Definitions.hex_70.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalE
import Theorems.hex_99.hex_0c.Thm_Formalism_L2_Th1_B_beESim
import Theorems.hex_13.hex_0b.Thm_Formalism_L2_Th1_B_first_cocycle_simeq_zero
import Theorems.hex_42.hex_e5.Thm_Formalism_L2_Th1_B_BeE_CubeE_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B
namespace Formalism.L2.Th1.B
theorem _root_.solution : CubeE := BeE.CubeE_of beESim first_cocycle_simeq_zero
end Formalism.L2.Th1.B
