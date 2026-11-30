-- Prove2me | solution 1 for GlobalTheory.Cont.IsHolExt.holValueAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:34:34.477225+00:00
-- url     : https://prove2.me/submissions/519b4c62-a405-4b21-8830-b8aad8958a2c

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Theorems.hex_bc.hex_45.Thm_GlobalTheory_Cont_IsHolExt_isMerExt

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
theorem _root_.solution (a : IsHolExt h U H) (hs : s₀ ∈ U) : HolValueAt h s₀ (H s₀) := ⟨H, a.isMerExt.isExtAt hs, a.2.1 s₀ hs, rfl⟩
end IsHolExt
end GlobalTheory.Cont
