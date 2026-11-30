-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_LaurentOrder___sub___72e1e824243c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:00:18.655885+00:00
-- url     : https://prove2.me/submissions/ece81fb1-957e-4045-b3ef-1479742802d4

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
variable {n : ℕ} (g : Fin n → Fin n → LaurentSeries k)
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution (j m : Fin n) :
    P.φ (g j m - if j = m then 1 else 0) = P.φ (g j m) - if j = m then 1 else 0 := by
  split_ifs <;> simp
end Formalism.WachCohomologyFacts.LaurentOrder
