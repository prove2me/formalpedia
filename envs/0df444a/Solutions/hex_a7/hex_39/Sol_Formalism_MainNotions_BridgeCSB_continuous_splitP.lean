-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.continuous_splitP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:59:55.337823+00:00
-- url     : https://prove2.me/submissions/9da71696-91ac-490a-ad50-e56efe17c44d

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Theorems.hex_d6.hex_2d.Thm_Formalism_MainNotions_BridgeCSB_continuous_mulP
import Theorems.hex_6d.hex_0b.Thm_Formalism_MainNotions_BridgeCSB_continuous_hPart
import Theorems.hex_f8.hex_a0.Thm_Formalism_MainNotions_BridgeCSB_continuous_dag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution : Continuous (splitP (k := k) (r := r)) :=
  continuous_hPart.prodMk (continuous_mulP.comp ((continuous_dag.comp continuous_hPart).prodMk continuous_id))
end Formalism.MainNotions.BridgeCSB
