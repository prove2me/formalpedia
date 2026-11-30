-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.fullShape_outcome_exhaustive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:21:49.652744+00:00
-- url     : https://prove2.me/submissions/00ef2fe4-66e7-415d-8db0-4cf897878b9e

import Definitions.hex_cd.hex_23.Def_V7_Proofs_Stage4AboveTwoFinalTrial_AnalyticBridge
import Definitions.hex_04.hex_99.Def_V7_Proofs_Stage2_GuardSoundness
import Definitions.hex_54.hex_34.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Certificate

set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
open V7.Stage3BelowTwoS3F
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution
    (hshape : FullShape p eps M D x0 oracle report m₁ m₂) :
    TrialOutcomeExhaustive report := by
  cases hshape with
  | primalSuccess => exact Or.inl ⟨_, rfl⟩
  | primalScale => exact Or.inr (Or.inl ⟨_, rfl⟩)
  | dualSuccess => exact Or.inl ⟨_, rfl⟩
  | dualScale => exact Or.inr (Or.inl ⟨_, rfl⟩)
  | radius => exact Or.inr (Or.inr ⟨_, rfl⟩)
end V7.Stage4AboveTwoFinalTrial
