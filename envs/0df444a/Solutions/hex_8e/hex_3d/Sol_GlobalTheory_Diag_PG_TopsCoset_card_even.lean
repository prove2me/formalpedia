-- Prove2me | solution 1 for GlobalTheory.Diag.PG.TopsCoset.card_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:13:39.515088+00:00
-- url     : https://prove2.me/submissions/d15b1ef3-d157-43b6-b8b4-733ca459b359

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Theorems.hex_00.hex_ca.Thm_GlobalTheory_Diag_PG_TopsCoset_succ_le
import Theorems.hex_1f.hex_36.Thm_GlobalTheory_Diag_PG_TopsCoset_card_mul
import Theorems.hex_0a.hex_d8.Thm_Formalism_HC_Frame_two_pow_dvd_ord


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
theorem _root_.solution {R : Ranks} {H : Host R} {J : ℕ} (h : TopsCoset H J) (hm : 2 * R.m ≤ 2 ^ R.e) :
    Even H.TT.card := by
  have h1 := h.succ_le hm
  have h2 : 2 ^ (J + 1) ∣ H.TT.card * 2 ^ J := by
    rw [h.card_mul (by omega)]; exact (pow_dvd_pow 2 h1).trans R.two_pow_dvd_ord
  rw [pow_succ'] at h2
  exact even_iff_two_dvd.2 (Nat.dvd_of_mul_dvd_mul_right (by positivity) h2)
end TopsCoset
end GlobalTheory.Diag.PG
