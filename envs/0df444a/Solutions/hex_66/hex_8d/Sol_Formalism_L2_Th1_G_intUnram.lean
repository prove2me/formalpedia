-- Prove2me | solution 1 for Formalism.L2.Th1.G.intUnram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:05:19.8672+00:00
-- url     : https://prove2.me/submissions/b1da5566-3512-4ecb-b833-2a239f672535

import Definitions.hex_28.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalC
import Definitions.hex_e7.hex_5e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveJetsUnramifiedHolds
import Definitions.hex_70.hex_f0.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalD
import Theorems.hex_aa.hex_f1.Thm_Formalism_L2_Th1_G_integral_unramified_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.G
namespace Formalism.L2.Th1.G
theorem _root_.solution : IntUnram := integral_unramified_holds
end Formalism.L2.Th1.G
