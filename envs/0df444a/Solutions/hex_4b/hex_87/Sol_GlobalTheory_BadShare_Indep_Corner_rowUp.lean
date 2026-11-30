-- Prove2me | solution 1 for GlobalTheory.BadShare.Indep.Corner.rowUp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:54:54.90223+00:00
-- url     : https://prove2.me/submissions/295fef3e-a395-40ed-a1b7-cf0ffe866204

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.Indep
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.BadShare.Indep
namespace Corner
theorem _root_.solution {k : ℕ} {h : GG g N} (H : Corner k h) : RowUp k h := by
  intro a ha
  refine ⟨by rw [H a a (Or.inl ha)]; simp, fun b hb => ?_⟩
  rw [H a b (Or.inl ha)]; simp [hb.ne']
end Corner
end GlobalTheory.BadShare.Indep
