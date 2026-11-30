-- Prove2me | solution 1 for Formalism.L2.Th1.B.gCob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:08:00.218162+00:00
-- url     : https://prove2.me/submissions/a97a1dea-b62b-4268-bae2-01b05d0bb92b

import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_c7.hex_bf.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_ConstantCoeffQuotientXSq
import Definitions.hex_87.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_AtVariableWeierstrassDerivative
import Definitions.hex_27.hex_43.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_DivLaw
import Definitions.hex_5a.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_CocycleDiffExpEquiv
import Definitions.hex_70.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalE
import Theorems.hex_a0.hex_58.Thm_Formalism_L2_Th1_B_wAdd
import Theorems.hex_49.hex_75.Thm_Formalism_L2_Th1_B_wPrimeU
import Theorems.hex_c4.hex_6a.Thm_Formalism_L2_Th1_B_GCob_GCob_of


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
theorem _root_.solution : GCob := GCob.GCob_of wAdd wPrimeU
end Formalism.L2.Th1.B
