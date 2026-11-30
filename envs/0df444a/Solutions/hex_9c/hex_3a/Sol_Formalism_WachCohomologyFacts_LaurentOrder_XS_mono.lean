-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.XS_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:48:00.894488+00:00
-- url     : https://prove2.me/submissions/a5a1aa2c-eb9b-4fc9-8e1c-211540c7e981

import Definitions.hex_43.hex_34.Def_Formalism_FrobeniusContraction_StatementB
import Definitions.hex_cd.hex_05.Def_Formalism_FrobeniusContraction_FrobeniusContractionProofs_LowestComponent
import Theorems.hex_c3.hex_be.Thm_Formalism_WachCohomologyFacts_LaurentOrder_ord_mono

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
variable {ℓ : ℕ} (P : PsiData k ℓ) {n : ℕ} (g : Fin n → Fin n → LaurentSeries k)
namespace Formalism.WachCohomologyFacts.LaurentOrder
theorem _root_.solution {b c : ℤ} {x : Fin n → LaurentSeries k} (hx : XS P b x) (h : c ≤ b) : XS P c x :=
  fun j => ⟨ord_mono (hx j).1 h, (hx j).2⟩
end Formalism.WachCohomologyFacts.LaurentOrder
