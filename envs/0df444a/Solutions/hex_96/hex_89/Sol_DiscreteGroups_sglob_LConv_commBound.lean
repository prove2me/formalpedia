-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.commBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:32:37.144502+00:00
-- url     : https://prove2.me/submissions/e2c23f3a-0d67-4f35-b7e8-add3c97d0a94

import Mathlib
import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_00.hex_b2.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvComm
import Theorems.hex_b4.hex_3f.Thm_DiscreteGroups_sglob_LConv_Comm_allP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.style.longLine false
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
namespace DiscreteGroups.sglob.LConv
theorem _root_.solution : CommBound := by
  intro l t
  obtain ⟨c, hc⟩ := Comm.allP l t
  exact ⟨c, hc⟩
end DiscreteGroups.sglob.LConv
