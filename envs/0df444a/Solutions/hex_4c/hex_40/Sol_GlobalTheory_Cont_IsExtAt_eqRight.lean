-- Prove2me | solution 1 for GlobalTheory.Cont.IsExtAt.eqRight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:24:26.462993+00:00
-- url     : https://prove2.me/submissions/3a30148f-eae7-4f98-8588-78ceecbf63c9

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
open GlobalTheory.Cont.IsExtAt
namespace GlobalTheory.Cont.IsExtAt
theorem _root_.solution (a : IsExtAt h s₀ H) : EqRight H h := by
  obtain ⟨U, hs, hU⟩ := a
  exact hU.2.2
end GlobalTheory.Cont.IsExtAt
