-- Prove2me | solution 1 for Formalism.L2.Th1.B.wAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:34:49.384375+00:00
-- url     : https://prove2.me/submissions/438729f0-73f4-49aa-83bb-17f23cb566e9

import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_c7.hex_bf.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_ConstantCoeffQuotientXSq
import Definitions.hex_87.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_AtVariableWeierstrassDerivative
import Definitions.hex_27.hex_43.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_DivLaw
import Definitions.hex_5a.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_CocycleDiffExpEquiv
import Definitions.hex_70.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalE
import Theorems.hex_35.hex_0c.Thm_Formalism_L2_Th1_B_SAdd_weierstrass_addition_holds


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
theorem _root_.solution : WAdd := SAdd.weierstrass_addition_holds
end Formalism.L2.Th1.B
