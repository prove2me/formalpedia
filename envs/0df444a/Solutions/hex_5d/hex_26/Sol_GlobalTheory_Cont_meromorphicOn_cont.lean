-- Prove2me | solution 1 for GlobalTheory.Cont.meromorphicOn_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:04:07.881649+00:00
-- url     : https://prove2.me/submissions/646b591c-abf7-4bcd-b789-24eb8bc5d3b6

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Theorems.hex_cd.hex_d5.Thm_GlobalTheory_Cont_IsExtAt_cont_eventuallyEq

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
theorem _root_.solution (h : ℂ → ℂ) : MeromorphicOn (cont h) (contDom h) := by
  intro s hs
  obtain ⟨H, ha⟩ := hs
  exact ha.meromorphicAt.congr ha.cont_eventuallyEq.symm
end GlobalTheory.Cont
