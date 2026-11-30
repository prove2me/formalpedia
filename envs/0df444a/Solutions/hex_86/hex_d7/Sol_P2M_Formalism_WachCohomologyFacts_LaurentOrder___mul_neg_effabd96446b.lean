-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_LaurentOrder___mul_neg_effabd96446b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:53:50.028875+00:00
-- url     : https://prove2.me/submissions/96857abc-9d70-4701-a543-f96a2fab2b35

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_c3.hex_45.Thm_Formalism_WachCohomologyFacts_LaurentOrder_V_mul_neg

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
theorem _root_.solution (m : ℤ) : Φ P m * Φ P (-m) = 1 := by
  rw [Φ, Φ, ← map_mul, V_mul_neg, map_one]
end Formalism.WachCohomologyFacts.LaurentOrder
