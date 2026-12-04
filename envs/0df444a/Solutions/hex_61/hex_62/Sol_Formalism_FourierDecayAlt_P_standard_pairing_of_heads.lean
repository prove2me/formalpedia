-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.standard_pairing_of_heads
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:15:16.958064+00:00
-- url     : https://prove2.me/submissions/230e9728-8fbf-4976-9116-9fbd54e5e432

import Definitions.hex_6e.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfParts
import Definitions.hex_5a.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModuleFormEqRadialFormOne
import Definitions.hex_20.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfHeads
import Theorems.hex_45.hex_24.Thm_Formalism_FourierDecayAlt_P_PBO_pStdOfHeads

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.P.PBO.PStdOfHeads := Formalism.FourierDecayAlt.P.PBO.pStdOfHeads
end Formalism.FourierDecayAlt.P
