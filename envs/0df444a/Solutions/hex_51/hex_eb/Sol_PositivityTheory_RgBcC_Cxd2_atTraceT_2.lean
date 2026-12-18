-- Prove2me | solution 2 for PositivityTheory.RgBcC.Cxd2.atTraceT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T10:43:25.89273+00:00
-- url     : https://prove2.me/submissions/cda2b9cd-6a14-4972-8973-9afe7a6c4f6f

import Definitions.hex_25.hex_d2.Def_P2M_RgBcC_ExtLExpand_7be38e40fc73
import Theorems.hex_10.hex_af.Thm_P2M_PositivityTheory_RgBcC_Cxd2_Alg_atTraceT__c4fd455df752


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxd2
namespace PositivityTheory.RgBcC.Cxd2
theorem _root_.solution : AtTraceT := Alg.atTraceT'
end PositivityTheory.RgBcC.Cxd2
