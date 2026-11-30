-- Prove2me | solution 1 for Formalism.L2.Th1.G.kernelTwo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:52:44.989037+00:00
-- url     : https://prove2.me/submissions/08f67c44-d9e7-4295-904b-4b93043785e9

import Definitions.hex_f5.hex_27.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalB
import Definitions.hex_cc.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_ThetaZeroJetsCurveHolds
import Definitions.hex_3d.hex_fe.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveKernelUnramOf
import Definitions.hex_28.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalC
import Theorems.hex_ed.hex_a2.Thm_Formalism_L2_Th1_G_kernel_two_holds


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
theorem _root_.solution : KernelTwo := kernel_two_holds
end Formalism.L2.Th1.G
