-- Prove2me | solution 1 for stdCharTR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:21:17.317959+00:00
-- url     : https://prove2.me/submissions/357c508e-cd18-42c6-b6f4-3c0730f79c3c

import Definitions.hex_cc.hex_58.Def_Formalism_PeriodIntegrals_StdCharTR
import Definitions.hex_9b.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StandardCharacterTrace_SumEmbeddingEqTrace
import Definitions.hex_94.hex_17.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_StdCharTR
import Theorems.hex_f8.hex_71.Thm_PI_StdCharTRWork_stdCharTR_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution : PI.StdCharTR.Target :=
  PI.StdCharTRWork.stdCharTR_main
