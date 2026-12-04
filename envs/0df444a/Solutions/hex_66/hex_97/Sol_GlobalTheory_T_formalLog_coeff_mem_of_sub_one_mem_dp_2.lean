-- Prove2me | solution 2 for GlobalTheory.T.formalLog_coeff_mem_of_sub_one_mem_dp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:42:32.444776+00:00
-- url     : https://prove2.me/submissions/4fd54c44-d19c-4fc4-9cdc-26bfad22a3dd

import Mathlib
import Definitions.hex_81.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalLogCoeffMemOfSubOneMemDp
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FormalExpMulFormalExpNeg
import Definitions.hex_57.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalLogCoeffMemOfSubOneMemDpStatement
import Theorems.hex_a5.hex_6b.Thm_GlobalTheory_DPLog_formalLog_in_of_sub_one_mem
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.FormalCalc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] [Algebra ℚ Q] (θ : B →+* O), IsFrame p Q θ → ∀ J : Ideal B, (∀ x ∈ J, ∃ y ∈ J, x ^ p = p * y) → ∀ (σ : Type) (h : MvPowerSeries σ B), constantCoeff h = 1 → (∀ α, coeff α (h - 1) ∈ J) → In J (formalLog (map (algebraMap B Q) h)) := by
  first | exact @GlobalTheory.DPLog.formalLog_in_of_sub_one_mem | exact GlobalTheory.DPLog.formalLog_in_of_sub_one_mem | (intros; apply GlobalTheory.DPLog.formalLog_in_of_sub_one_mem <;> assumption)
end _root_.GlobalTheory.T
