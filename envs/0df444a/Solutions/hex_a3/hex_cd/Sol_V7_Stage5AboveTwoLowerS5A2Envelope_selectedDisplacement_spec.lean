-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.selectedDisplacement_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:47:51.910174+00:00
-- url     : https://prove2.me/submissions/61fb8087-5bab-495d-befc-2fcbeca9722a

import Definitions.hex_42.hex_81.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_DimensionControl
import Definitions.hex_33.hex_47.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeDerivative

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Asymptotics
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution (kernel : SmoothingKernelData p d)
    (chi : ℝ) (ell : Point d → ℝ) (x : Point d)
    (hex : ∃ v : Point d,
      IsInfimalMinimizer kernel chi ell x v ∧
        lpNorm p v ≤ chi - chi / 4) :
    IsInfimalMinimizer kernel chi ell x
        (selectedDisplacement kernel chi ell x) ∧
      lpNorm p (selectedDisplacement kernel chi ell x) ≤ chi - chi / 4 := by
  classical
  rw [selectedDisplacement, dif_pos hex]
  exact Classical.choose_spec hex
end V7.Stage5AboveTwoLowerS5A2Envelope
