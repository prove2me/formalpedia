-- Prove2me | solution 1 for Formalism.WachCohomologyFacts.LaurentOrder.psi_order_one_of_order_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:57:05.367193+00:00
-- url     : https://prove2.me/submissions/9177a366-2ad7-4976-a564-076a38d65571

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
theorem _root_.solution (hℓ : 1 ≤ ℓ) {x : LaurentSeries k} (hx : Ord 2 x) : Ord 1 (P.ψ x) := by
  have : P.ψ x ∈ P.ψ '' {x | Ord 2 x} := ⟨x, hx, rfl⟩
  rw [P.ψ_high 2 le_rfl (by omega)] at this
  exact this
end Formalism.WachCohomologyFacts.LaurentOrder
