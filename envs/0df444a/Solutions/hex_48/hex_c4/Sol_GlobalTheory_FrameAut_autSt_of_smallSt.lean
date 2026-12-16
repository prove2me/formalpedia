-- Prove2me | solution 1 for GlobalTheory.FrameAut.autSt_of_smallSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:25:19.7683+00:00
-- url     : https://prove2.me/submissions/c266f231-c502-463c-9022-99005a0356a5

import Mathlib
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_28.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphyFromSmallExponentStatement
import Definitions.hex_80.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallEstimateImpliesFrameAutomorphy
import Theorems.hex_29.hex_1a.Thm_GlobalTheory_T_automorphy_from_small_exponent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace GlobalTheory.FrameAut
theorem _root_.solution : GlobalTheory.ExpTie.SmallSt → GlobalTheory.FrameAut.AutSt :=
  GlobalTheory.T.automorphy_from_small_exponent
end GlobalTheory.FrameAut
