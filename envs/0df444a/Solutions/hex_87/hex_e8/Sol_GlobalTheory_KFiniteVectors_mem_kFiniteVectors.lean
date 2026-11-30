-- Prove2me | solution 1 for GlobalTheory.KFiniteVectors.mem_kFiniteVectors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:55:59.671269+00:00
-- url     : https://prove2.me/submissions/6d43dd96-5702-4f8a-8396-adfe4b6192c1

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsKStableOnKFiniteVectors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.KFiniteVectors
open Formalism.MainNotions.S
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.KFiniteVectors
theorem _root_.solution (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (v : H) :
    v ∈ kFiniteVectors ε σ ↔ IsKFin ε σ v := by
  exact Iff.rfl
end GlobalTheory.KFiniteVectors
