-- Prove2me | solution 1 for Formalism.BasicNotions.factTrOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T09:38:46.890157+00:00
-- url     : https://prove2.me/submissions/32291957-cb14-4275-bc61-2832e8f078be

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Theorems.hex_b8.hex_00.Thm_Formalism_BasicNotions_Host_exists_trace_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions
open NumberField
variable {R : Ranks}
namespace Formalism.BasicNotions
theorem _root_.solution (D : D7) : ∃ c : 𝓞 D.host.E, (c : D.host.E) + D.host.conj c = 1 :=
  D.host.exists_trace_one
end Formalism.BasicNotions
