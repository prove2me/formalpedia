-- Prove2me | solution 1 for Formalism.L2.Th1.B.wPrimeU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:58:28.527357+00:00
-- url     : https://prove2.me/submissions/7ac0008d-8933-4d50-a15a-22e89163adf8

import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_c7.hex_bf.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_ConstantCoeffQuotientXSq
import Definitions.hex_87.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_AtVariableWeierstrassDerivative
import Definitions.hex_27.hex_43.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_DivLaw
import Definitions.hex_5a.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_CocycleDiffExpEquiv
import Definitions.hex_70.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalE
import Theorems.hex_e1.hex_c5.Thm_Formalism_L2_Th1_B_GCob_weierstrass_derivative_unit_holds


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
theorem _root_.solution : WPrimeU := GCob.weierstrass_derivative_unit_holds
end Formalism.L2.Th1.B
