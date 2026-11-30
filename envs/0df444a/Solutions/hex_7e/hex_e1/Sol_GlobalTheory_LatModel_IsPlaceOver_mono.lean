-- Prove2me | solution 1 for GlobalTheory.LatModel.IsPlaceOver.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:12:02.86593+00:00
-- url     : https://prove2.me/submissions/995e86e1-51f4-44e6-bbff-b9c5d4beeea1

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyOfForall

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
open GlobalTheory.LatVal
open GlobalTheory GlobalTheory.LatModel
variable {l : ℕ} [Fact l.Prime] {lam : algebraicClosure ℚ ℂ →+* ℂ_[l]}
namespace GlobalTheory.LatModel
namespace IsPlaceOver
theorem _root_.solution {k k' : IntermediateField ℚ ℂ} {R : Subring ℂ} (h : k ≤ k')
    (hR : IsPlaceOver l lam k' R) : IsPlaceOver l lam k R :=
  ⟨hR.1, hR.2.1, fun x hx hs ↦ hR.2.2 x (h hx) hs⟩
end IsPlaceOver
end GlobalTheory.LatModel
