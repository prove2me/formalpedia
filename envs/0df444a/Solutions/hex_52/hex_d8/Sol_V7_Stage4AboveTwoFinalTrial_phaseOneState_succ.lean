-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.phaseOneState_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:14:34.789562+00:00
-- url     : https://prove2.me/submissions/50e87dca-353d-4bad-8711-9c086a2f3113

import Definitions.hex_36.hex_a9.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Shapes
import Definitions.hex_eb.hex_03.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Semantics
import Theorems.hex_c3.hex_9a.Thm_V7_Stage4AboveTwoFinalTrial_normalizedGradient_phaseOne
import Theorems.hex_1a.hex_e9.Thm_V7_Stage3BelowTwoS3F_primalState_succ
import Theorems.hex_e1.hex_5a.Thm_V7_Stage4AboveTwoFinalTrial_primalState_succ


set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
open V7.Stage3BelowTwoS3F
attribute [local instance] V7.Stage4AboveTwoFinalTrial.semanticsPropDecidable
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (k : ℕ) :
    phaseOneState p eps M D x0 oracle (k + 1) =
      let state := phaseOneState p eps M D x0 oracle k
      let sNext := state.s - increment p (etaF p) (nF p eps M D) k •
        normalizedGradient M D (phaseOneObs p eps M D x0 oracle k)
      let vNext := aboveMirrorMap p sNext
      let xNext :=
        (weight p (etaF p) (nF p eps M D) k /
          weight p (etaF p) (nF p eps M D) (k + 1)) • state.x +
        (increment p (etaF p) (nF p eps M D) (k + 1) /
          weight p (etaF p) (nF p eps M D) (k + 1)) • vNext +
        (increment p (etaF p) (nF p eps M D) k /
          weight p (etaF p) (nF p eps M D) (k + 1)) • (vNext - state.v)
      ⟨sNext, vNext, xNext⟩ := by
  unfold phaseOneState
  rw [primalState_succ, normalizedGradient_phaseOne]
  rfl
end V7.Stage4AboveTwoFinalTrial
