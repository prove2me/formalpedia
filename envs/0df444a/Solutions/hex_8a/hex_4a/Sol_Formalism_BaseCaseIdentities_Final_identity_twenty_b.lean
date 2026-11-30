-- Prove2me | solution 1 for Formalism.BaseCaseIdentities.Final.identity_twenty_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T16:23:43.143286+00:00
-- url     : https://prove2.me/submissions/0ebfbcf6-5096-489c-949b-84eb1e8b732c

import Definitions.hex_e3.hex_e4.Def_Formalism_FrobeniusBaseCase_FrobeniusBaseCaseProofs_SecondWayHolds
import Definitions.hex_93.hex_5a.Def_Formalism_FrobeniusBaseCase_FrobeniusBaseCaseProofs_BaseCaseFalseGeneralHolds
import Definitions.hex_5e.hex_d7.Def_Formalism_FrobeniusBaseCase_FrobeniusBaseCaseProofs_FixAll
import Definitions.hex_df.hex_df.Def_Formalism_FrobeniusBaseCase_BaseCaseFalseGeneral
import Theorems.hex_d0.hex_35.Thm_Formalism_BaseCaseIdentities_geomSlopeIdentity_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BaseCaseIdentities Formalism.BaseCaseIdentities.Final
open Formalism.BaseCaseIdentities
namespace Formalism.BaseCaseIdentities.Final
theorem _root_.solution : GeomSlopeIdentity := geomSlopeIdentity_statement
end Formalism.BaseCaseIdentities.Final
