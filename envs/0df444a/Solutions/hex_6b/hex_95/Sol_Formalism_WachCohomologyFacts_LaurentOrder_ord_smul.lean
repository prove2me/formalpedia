-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.ord_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:24:07.119343+00:00
-- url     : https://prove2.me/submissions/54347436-4185-4a04-a961-8eb3cfd3887d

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
theorem _root_.solution {j : ℤ} (r : k) {x : LaurentSeries k} (hx : Ord j x) : Ord j (r • x) :=
  fun i hi => by rw [HahnSeries.coeff_smul, hx i hi, smul_zero]
end Formalism.WachCohomologyFacts.LaurentOrder
