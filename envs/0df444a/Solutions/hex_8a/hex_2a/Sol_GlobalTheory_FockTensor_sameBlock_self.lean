-- Prove2me | solution 1 for GlobalTheory.FockTensor.sameBlock_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:59:19.128573+00:00
-- url     : https://prove2.me/submissions/1565afd9-c8b0-460c-841e-e1799e90dc66

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockTensor
open Formalism.BasicNotions.TH Matrix
namespace GlobalTheory.FockTensor
theorem _root_.solution {p q : ℕ} (a : Ix p q) : sameBlock a a := by
  cases a <;> trivial
end GlobalTheory.FockTensor
