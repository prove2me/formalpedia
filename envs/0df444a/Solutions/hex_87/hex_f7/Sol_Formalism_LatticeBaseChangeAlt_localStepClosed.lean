-- Prove2me | solution 1 for Formalism.LatticeBaseChangeAlt.localStepClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T17:17:51.926357+00:00
-- url     : https://prove2.me/submissions/e6a28cc0-87b3-4ab6-9081-272d3f6ff5ea

import Definitions.hex_fe.hex_1b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_LocalStepClosedOf
import Definitions.hex_98.hex_97.Def_Formalism_FilteredPoleLength_LocalDescentLevels_LeadingTermLength
import Definitions.hex_53.hex_d9.Def_Formalism_FilteredPoleLength_LocalDescentLevels_LocalStepClosed
import Theorems.hex_e2.hex_60.Thm_Formalism_LatticeBaseChangeAlt_leadingTermLength
import Theorems.hex_31.hex_fc.Thm_Formalism_LatticeBaseChangeAlt_localStepClosed_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.LatticeBaseChangeAlt
namespace Formalism.LatticeBaseChangeAlt
theorem _root_.solution : LocalStepClosed := localStepClosed_of leadingTermLength
end Formalism.LatticeBaseChangeAlt
