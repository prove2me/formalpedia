-- Prove2me | solution 1 for GlobalTheory.Cont.HolValueAt.div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:34:42.719538+00:00
-- url     : https://prove2.me/submissions/76cbadc7-c06b-4795-9b35-a3ad95f4d96c

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Theorems.hex_96.hex_21.Thm_GlobalTheory_Cont_IsExtAt_div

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
namespace HolValueAt
theorem _root_.solution (a : HolValueAt h s₀ c) (b : HolValueAt h' s₀ c') (h0 : c' ≠ 0) :
    HolValueAt (fun s => h s / h' s) s₀ (c / c') := by
  obtain ⟨H, ha, han, rfl⟩ := a
  obtain ⟨H', hb, hbn, rfl⟩ := b
  exact ⟨fun s => H s / H' s, ha.div hb, han.div hbn h0, rfl⟩
end HolValueAt
end GlobalTheory.Cont
