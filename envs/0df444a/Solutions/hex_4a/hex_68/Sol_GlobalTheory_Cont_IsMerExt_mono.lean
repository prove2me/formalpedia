-- Prove2me | solution 1 for GlobalTheory.Cont.IsMerExt.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:29:56.129737+00:00
-- url     : https://prove2.me/submissions/36301d3f-e58a-41ab-922a-e82d726ff15c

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
namespace IsMerExt
theorem _root_.solution (a : IsMerExt h U H) (b : IsRightDomain U') (e : U' ⊆ U) : IsMerExt h U' H := ⟨b, fun x hx => a.2.1 x (e hx), a.2.2⟩
end IsMerExt
end GlobalTheory.Cont
