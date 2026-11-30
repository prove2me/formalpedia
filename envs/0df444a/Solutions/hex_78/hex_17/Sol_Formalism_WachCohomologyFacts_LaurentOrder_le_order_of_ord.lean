-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.le_order_of_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T18:35:55.565372+00:00
-- url     : https://prove2.me/submissions/b1ff73c5-e723-423b-a0d0-d748ba720374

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
theorem _root_.solution {j : ℤ} {x : LaurentSeries k} (hx0 : x ≠ 0) (hx : Ord j x) : j ≤ x.order := by
  by_contra h
  push Not at h
  exact hx0 (HahnSeries.coeff_order_eq_zero.mp (hx _ h))
end Formalism.WachCohomologyFacts.LaurentOrder
