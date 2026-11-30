-- Prove2me | solution 1 for GlobalTheory.Cont.HolValueAt.analyticAt_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:04:05.638492+00:00
-- url     : https://prove2.me/submissions/ec5e1afd-0a07-4e14-b72b-c53649af0176

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_Cont_HolValueAt_valueAt
import Theorems.hex_e9.hex_3c.Thm_GlobalTheory_Cont_ValueAt_cont_eq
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
namespace HolValueAt
theorem _root_.solution (a : HolValueAt h s₀ c) : AnalyticAt ℂ (cont h) s₀ := by
  obtain ⟨H, ha, han, hv⟩ := id a
  have e1 := ha.cont_eventuallyEq
  have e2 : cont h s₀ = H s₀ := by rw [a.valueAt.cont_eq, hv]
  have e3 : H =ᶠ[𝓝 s₀] cont h := by
    have e4 := e1.symm
    rw [EventuallyEq, eventually_nhdsWithin_iff] at e4
    filter_upwards [e4] with s hs
    by_cases hss : s = s₀
    · rw [hss]
      exact e2.symm
    · exact hs hss
  exact han.congr e3
end HolValueAt
end GlobalTheory.Cont
