-- Prove2me | solution 1 for GlobalTheory.ChamberFlip.upBot_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:13:47.567877+00:00
-- url     : https://prove2.me/submissions/72c63faf-bd7f-4171-97eb-15c77f7d1b72

import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRootInvolutionParabolic
import Theorems.hex_7b.hex_b1.Thm_GlobalTheory_ChamberFlip_below_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
noncomputable section
open GlobalTheory GlobalTheory.ChamberFlip
open Finset GlobalTheory.Chamber
variable {k : ℕ}
namespace GlobalTheory.ChamberFlip
theorem _root_.solution {S : Finset (SV k)} (hn : S.Nonempty) (hS : ∀ x ∈ S, ∀ y ∈ S, Below x y ∨ Below y x) :
    upBot S ∈ S ∧ ∀ b ∈ S, Below (upBot S) b := by
  have h : ∃ a ∈ S, ∀ b ∈ S, Below a b :=
    exists_top (r := fun a b => Below b a) (fun a b c h h' => below_trans h' h) S hn fun x hx y hy => hS y hy x hx
  rw [upBot, dif_pos h]
  exact h.choose_spec
end GlobalTheory.ChamberFlip
