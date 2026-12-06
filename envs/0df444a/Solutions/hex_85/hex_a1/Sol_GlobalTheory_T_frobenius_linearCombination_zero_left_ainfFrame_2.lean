-- Prove2me | solution 2 for GlobalTheory.T.frobenius_linearCombination_zero_left_ainfFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T22:22:45.40514+00:00
-- url     : https://prove2.me/submissions/dddccda1-c512-4c97-b205-553aaab46286

import Mathlib
import Definitions.hex_84.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusLinearCombinationZeroLeftAinfFrame
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_a1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusLinearCombinationZeroLeftAinfFrameStatement
import Theorems.hex_c9.hex_2b.Thm_GlobalTheory_frob_comb_zero_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (ε : PreTilt O p) (F : BFrame ε) (d k : ℕ) (e : Fin d ⊕ Fin k → MvPowerSeries (Fin d) F.Q) (U : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) F.B), (∀ i, In (⊤ : Ideal F.B) (frob p F.s (e i) - comb (fun l => (U * blk d k (p : F.B) 1) l i) e)) → ∀ b : Fin k → F.B, In (⊤ : Ideal F.B) (frob p F.s (comb (Sum.elim (fun _ => 0) b) e) - comb (U.mulVec (fun j => F.σ ((Sum.elim (fun _ => 0) b : Fin d ⊕ Fin k → F.B) j))) e) := by
  first | exact @GlobalTheory.frob_comb_zero_left | exact GlobalTheory.frob_comb_zero_left | (intros; apply GlobalTheory.frob_comb_zero_left <;> assumption)
end _root_.GlobalTheory.T
