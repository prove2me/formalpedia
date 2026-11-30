-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.ord_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:23:34.738021+00:00
-- url     : https://prove2.me/submissions/7d04b5f7-86cb-4a8c-aaaf-44d00054aec1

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
variable {ℓ : ℕ} (P : PsiData k ℓ)
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution : Ord 0 (1 : LaurentSeries k) := fun i hi => by
  rw [HahnSeries.coeff_one, if_neg (by omega)]
end Formalism.WachCohomologyFacts.LaurentOrder
