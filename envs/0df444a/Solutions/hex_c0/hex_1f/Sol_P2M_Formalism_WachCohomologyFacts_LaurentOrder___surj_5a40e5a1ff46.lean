-- Prove2me | solution 1 for P2M_Formalism_WachCohomologyFacts_LaurentOrder___surj_5a40e5a1ff46
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:40:19.742806+00:00
-- url     : https://prove2.me/submissions/e70bf494-dbcf-4f98-920f-ab492ed87d59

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
theorem _root_.solution {c : ℤ} (h1 : 2 - (ℓ : ℤ) ≤ c) (h2 : c ≤ 1) {y : LaurentSeries k} (hy : Ord 0 y) :
    ∃ z, Ord c z ∧ P.ψ z = y := by
  have : y ∈ ({x | Ord 0 x} : Set (LaurentSeries k)) := hy
  rw [← P.ψ_low c h1 h2] at this
  obtain ⟨z, hz, e⟩ := this
  exact ⟨z, hz, e⟩
end Formalism.WachCohomologyFacts.LaurentOrder
