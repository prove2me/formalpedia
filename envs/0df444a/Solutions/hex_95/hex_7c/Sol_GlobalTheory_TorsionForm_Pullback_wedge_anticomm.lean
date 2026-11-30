-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.wedge_anticomm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:48:10.706806+00:00
-- url     : https://prove2.me/submissions/d0c463cd-f5b2-4bab-8867-936d712ae1a0

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeOfLt
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_TorsionForm_Pullback_wedge_wedge_of_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
namespace GlobalTheory.TorsionForm.Pullback
theorem _root_.solution : ∀ {m : ℕ} (i k : Fin m) (w : Ext m), wedge i (wedge k w) = -wedge k (wedge i w) := by
  intro m i k w
  rcases lt_trichotomy i k with h | rfl | h
  · exact wedge_wedge_of_lt h w
  · funext S
    simp [wedge]
  · rw [wedge_wedge_of_lt h w, neg_neg]
end GlobalTheory.TorsionForm.Pullback
