-- Prove2me | solution 1 for GlobalTheory.Diag.PG.TopsCoset.card_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:07:12.588453+00:00
-- url     : https://prove2.me/submissions/d51e92ef-19bb-4d37-bcb6-151c6f1cb7b7

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Theorems.hex_1f.hex_36.Thm_GlobalTheory_Diag_PG_TopsCoset_card_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG
open Formalism.BasicNotions
variable (D : D7)
namespace GlobalTheory.Diag.PG
namespace TopsCoset
theorem _root_.solution {R : Ranks} {H : Host R} {J : ℕ} (h : TopsCoset H J) (hJ : J ≤ R.e) :
    H.TT.card = R.n / 2 ^ J := by
  rw [← h.card_mul hJ, Nat.mul_div_cancel _ (by positivity)]
end TopsCoset
end GlobalTheory.Diag.PG
