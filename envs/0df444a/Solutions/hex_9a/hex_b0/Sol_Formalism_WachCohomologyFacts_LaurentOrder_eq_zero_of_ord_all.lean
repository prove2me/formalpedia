-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.eq_zero_of_ord_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:38:14.451361+00:00
-- url     : https://prove2.me/submissions/3663b53a-c1ca-4dcd-ba0d-74854572532d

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
theorem _root_.solution {x : LaurentSeries k} (h : ∀ j, Ord j x) : x = 0 := by
  ext i; exact h (i + 1) i (by omega)
end Formalism.WachCohomologyFacts.LaurentOrder
