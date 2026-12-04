-- Prove2me | solution 1 for Formalism.IndefR.CxPass.cutPassage3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:57:28.787402+00:00
-- url     : https://prove2.me/submissions/fd2be68a-cb3c-46d7-9e1b-4fdde5efecee

import Mathlib
import Definitions.hex_89.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_CutPassage3SOfSteps
import Definitions.hex_8d.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoSpec
import Definitions.hex_f4.hex_5e.Def_Formalism_LocalToGlobal_IndefiniteReal_MajorantAtBaseEqInnerOfPackage
import Definitions.hex_ec.hex_34.Def_Formalism_LocalToGlobal_IndefiniteReal_RowGSurj
import Definitions.hex_89.hex_4b.Def_Formalism_LocalToGlobal_IndefiniteReal_PGoodOfRho
import Definitions.hex_ff.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_CutPassage3
import Theorems.hex_3b.hex_30.Thm_Formalism_IndefR_CxPass_cutPassage3S
import Theorems.hex_aa.hex_eb.Thm_Formalism_IndefR_CxPass_cutPassage3_of_S


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IndefR Formalism.IndefR.CxPass
namespace Formalism.IndefR.CxPass
theorem _root_.solution : CutPassage3 := cutPassage3_of_S cutPassage3S
end Formalism.IndefR.CxPass
