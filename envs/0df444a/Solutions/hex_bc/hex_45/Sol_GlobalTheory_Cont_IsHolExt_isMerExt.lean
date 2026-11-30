-- Prove2me | solution 1 for GlobalTheory.Cont.IsHolExt.isMerExt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:23:06.999053+00:00
-- url     : https://prove2.me/submissions/0a25ee1c-6f82-4a63-bf45-91ad5417e39f

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cont
open Filter Topology Set GlobalTheory.ThetaInner
variable {σ τ : ℝ} {U U' : Set ℂ} {h h' H H' : ℂ → ℂ} {s s₀ c c' : ℂ} {n : ℤ} {k : ℕ}
namespace GlobalTheory.Cont
namespace IsHolExt
theorem _root_.solution (a : IsHolExt h U H) : IsMerExt h U H := ⟨a.1, a.2.1.meromorphicOn, a.2.2⟩
end IsHolExt
end GlobalTheory.Cont
