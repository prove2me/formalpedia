-- Prove2me | solution 1 for GlobalTheory.frame_term_continuousAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:13:37.144219+00:00
-- url     : https://prove2.me/submissions/d6c27332-4d6c-4b36-b9f7-d610c5ce49f5

import Mathlib
import Definitions.hex_55.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingSectionQuotientLimit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {X : Type} [TopologicalSpace X] (ρ : ℝ × ℝ → ℝ) (hρ : Continuous ρ)
    (a : ℝ × ℝ → ℂ) (c : X → ℂ) (p : X → ℝ × ℝ) (hp : Continuous p) (x : X)
    (h : p x ∈ tsupport ρ → ContinuousAt a (p x) ∧ ContinuousAt c x) :
    ContinuousAt (fun y => (ρ (p y) : ℂ) * a (p y) * c y) x := by
  by_cases hx : p x ∈ tsupport ρ
  · obtain ⟨ha, hc⟩ := h hx
    have h1 : ContinuousAt (fun y => (ρ (p y) : ℂ)) x :=
      (Complex.continuous_ofReal.comp (hρ.comp hp)).continuousAt
    exact (h1.mul (ha.comp hp.continuousAt)).mul hc
  · have h0 : ρ =ᶠ[𝓝 (p x)] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have h0' : (fun y => (ρ (p y) : ℂ) * a (p y) * c y) =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
      filter_upwards [hp.continuousAt.preimage_mem_nhds h0] with y hy
      simp only [mem_preimage, mem_setOf_eq, Pi.zero_apply] at hy
      simp [hy]
    exact continuousAt_const.congr h0'.symm
end GlobalTheory
