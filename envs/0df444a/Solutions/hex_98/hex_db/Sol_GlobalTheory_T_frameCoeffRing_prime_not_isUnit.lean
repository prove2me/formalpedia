-- Prove2me | solution 1 for GlobalTheory.T.frameCoeffRing_prime_not_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T20:47:24.608753+00:00
-- url     : https://prove2.me/submissions/072e04ad-4c1a-495c-b4f1-06cb57416b5e

import Mathlib
import Definitions.hex_0e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoeffRingPrimeNotIsUnit
import Definitions.hex_20.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBlockOfOccurs
import Definitions.hex_29.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoeffRingPrimeNotIsUnitStatement
import Theorems.hex_0a.hex_ca.Thm_GlobalTheory_ExpFrame_Frame_prime_not_isUnit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ExpFrame
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (ι : Type) (N : ℕ) (F : Frame l ι N), F.Ok → ¬ IsUnit ((l : ℕ) : F.O) := by
  first | exact @GlobalTheory.ExpFrame.Frame.prime_not_isUnit | exact GlobalTheory.ExpFrame.Frame.prime_not_isUnit | (intros; apply GlobalTheory.ExpFrame.Frame.prime_not_isUnit <;> assumption)
end _root_.GlobalTheory.T
