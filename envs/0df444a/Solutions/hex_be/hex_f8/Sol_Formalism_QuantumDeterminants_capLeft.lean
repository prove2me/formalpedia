-- Prove2me | solution 1 for Formalism.QuantumDeterminants.capLeft
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T17:03:28.848676+00:00
-- url     : https://prove2.me/submissions/c1083550-447e-4ee2-9b61-9333b0742412

import Definitions.hex_d2.hex_e5.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_IOLeft
import Definitions.hex_9a.hex_e4.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_IOCentral
import Definitions.hex_52.hex_b1.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_CapelliHighestWeightConjugated
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Theorems.hex_d7.hex_ae.Thm_Formalism_QuantumDeterminants_capelli_left_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.QuantumDeterminants
namespace Formalism.QuantumDeterminants
theorem _root_.solution : CapLeft := capelli_left_holds
end Formalism.QuantumDeterminants
