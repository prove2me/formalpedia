-- Prove2me | solution 1 for Formalism.QuantumDeterminants.lowKDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T17:20:34.272228+00:00
-- url     : https://prove2.me/submissions/a49eabf6-c5f5-4d0c-a5af-b6c0d066b006

import Definitions.hex_36.hex_a3.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_DSLowK
import Definitions.hex_8b.hex_7b.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_DSFdeg
import Definitions.hex_e6.hex_ff.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_DSRatio
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Theorems.hex_85.hex_31.Thm_Formalism_QuantumDeterminants_low_k_differentiable_holds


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
theorem _root_.solution : LowKDiff := low_k_differentiable_holds
end Formalism.QuantumDeterminants
