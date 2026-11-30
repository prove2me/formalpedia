-- Prove2me | solution 1 for P2M_GlobalTheory_T_isReduced_quotient_of_artinian_of_maximal_le__51b561f1b664
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:55.600592+00:00
-- url     : https://prove2.me/submissions/00a510ec-9870-46c9-b48e-4b9941b8c16b

import Mathlib
import Definitions.hex_d8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsReducedQuotientOfArtinianOfMaximalLe
import Mathlib
import Definitions.hex_ee.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsReducedQuotientOfArtinianOfMaximalLeStatement
import Theorems.hex_a9.hex_ec.Thm_GlobalTheory_isReduced_quotient_of_artinian_of_maximal_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] (I : Ideal A), IsArtinianRing (A ⧸ I) →
    (∀ m : Ideal A, m.IsMaximal → I ≤ m → m ≤ I ⊔ m ^ 2) → IsReduced (A ⧸ I) := by
  first | (exact @GlobalTheory.isReduced_quotient_of_artinian_of_maximal_le) | (exact GlobalTheory.isReduced_quotient_of_artinian_of_maximal_le) | (intros; apply GlobalTheory.isReduced_quotient_of_artinian_of_maximal_le  <;> assumption)
end _root_.GlobalTheory.T
