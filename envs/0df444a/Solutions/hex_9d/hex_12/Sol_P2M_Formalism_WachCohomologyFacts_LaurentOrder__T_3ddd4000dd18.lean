-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_LaurentOrder__T_3ddd4000dd18
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:23.594492+00:00
-- url     : https://prove2.me/submissions/3f9bb53c-5e0b-4988-b07d-c61676b078f3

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
theorem _root_.solution {x : LaurentSeries k} (h : P.ψ x = 0) : P.ψ (P.γ x - x) = 0 := by
  rw [map_sub, P.ψ_γ, h, map_zero, sub_zero]
end Formalism.WachCohomologyFacts.LaurentOrder
