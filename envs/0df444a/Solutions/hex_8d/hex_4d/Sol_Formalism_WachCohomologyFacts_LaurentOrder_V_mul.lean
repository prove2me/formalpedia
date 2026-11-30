-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.V_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:47:57.123211+00:00
-- url     : https://prove2.me/submissions/4f8ab907-6538-43e9-b943-82ca17182442

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WachCohomologyFacts.TopB
open Formalism Formalism.WachCohomologyFacts Formalism.WachCohomologyFacts.LaurentOrder
variable {k : Type} [Field k]
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution (m n : ℤ) : V k m * V k n = V k (m + n) := by
  simp [V, HahnSeries.single_mul_single]
end Formalism.WachCohomologyFacts.LaurentOrder
