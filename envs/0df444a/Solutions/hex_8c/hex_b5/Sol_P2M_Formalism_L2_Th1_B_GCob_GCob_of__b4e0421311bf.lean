-- Prove2me | solution 1 for P2M_Formalism_L2_Th1_B_GCob_GCob_of__b4e0421311bf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:39:00.607135+00:00
-- url     : https://prove2.me/submissions/6c678ebc-1422-4ccc-9667-bc1f2eaeee3b

import Mathlib
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_e0.hex_82.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementE
import Definitions.hex_87.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_AtVariableWeierstrassDerivative
import Theorems.hex_e1.hex_c5.Thm_Formalism_L2_Th1_B_GCob_weierstrass_derivative_unit_holds
import Theorems.hex_c4.hex_6a.Thm_Formalism_L2_Th1_B_GCob_GCob_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.GCob
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob)
namespace Formalism.L2.Th1.B.GCob
theorem _root_.solution (hW : WAdd) : GCob := GCob_of hW weierstrass_derivative_unit_holds
end Formalism.L2.Th1.B.GCob
