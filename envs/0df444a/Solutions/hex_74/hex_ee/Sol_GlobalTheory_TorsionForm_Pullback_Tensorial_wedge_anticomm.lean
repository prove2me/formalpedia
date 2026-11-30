-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Pullback.Tensorial.wedge_anticomm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:51:42.430223+00:00
-- url     : https://prove2.me/submissions/1a6b3cc9-d1ab-4359-bd6e-428c56198db6

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_db.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplit
import Theorems.hex_09.hex_bc.Thm_GlobalTheory_TorsionForm_Pullback_Tensorial_wedge_anticomm_of_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback GlobalTheory.TorsionForm.Pullback.Tensorial
namespace GlobalTheory.TorsionForm.Pullback.Tensorial
theorem _root_.solution {m : ℕ} (i j : Fin m) (w : Ext m) :
    wedge i (wedge j w) = -wedge j (wedge i w) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact wedge_anticomm_of_lt h w
  · funext S; simp [wedge]
  · rw [wedge_anticomm_of_lt h w, neg_neg]
end GlobalTheory.TorsionForm.Pullback.Tensorial
