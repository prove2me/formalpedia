-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_LaurentOrder___single0_54b3f115c482
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:53:59.129221+00:00
-- url     : https://prove2.me/submissions/665d57c4-1019-4e6b-8df0-d4a437899161

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_66.hex_b9.Thm_Formalism_WachCohomologyFacts_LaurentOrder_algebraMap_eq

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
theorem _root_.solution (r : k) : P.φ (HahnSeries.single 0 r) = HahnSeries.single 0 r := by
  rw [← algebraMap_eq]; exact P.φ.commutes r
end Formalism.WachCohomologyFacts.LaurentOrder
