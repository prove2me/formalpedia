-- Prove2me | solution 1 for GlobalTheory.HoloLog.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:53.813867+00:00
-- url     : https://prove2.me/submissions/d0db79b8-761b-4d52-9b40-defb51b8e37a

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_e1.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingHolomorphicExpLogConvex
import Theorems.hex_15.hex_fb.Thm_GlobalTheory_HoloLog_differentiableAt_of_exp_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.HoloLog
namespace GlobalTheory.HoloLog
theorem _root_.solution : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {V : Set F}, IsOpen V → Convex ℝ V → ∀ h : F → ℂ, DifferentiableOn ℂ h V → (∀ x ∈ V, h x ≠ 0) → ∃ a : F → ℂ, DifferentiableOn ℂ a V ∧ ∀ x ∈ V, h x = Complex.exp (a x) := by
  intro F _ _ V hVo hVc h hh h0
  rcases V.eq_empty_or_nonempty with hne | hne
  · exact ⟨0, by simp [hne], by simp [hne]⟩
  have hsc : IsSimplyConnected V := by
    haveI : ContractibleSpace V := hVc.contractibleSpace hne
    exact (inferInstance : SimplyConnectedSpace V)
  obtain ⟨f, hfc, hfe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hVo hh.continuousOn
    (fun ⟨x, hx, hx0⟩ => h0 x hx hx0)
  have he : ∀ x ∈ V, Complex.exp (f x) = h x := fun x hx => hfe hx
  refine ⟨f, fun x hx => (differentiableAt_of_exp_eq hVo hh h0 hfc he hx).differentiableWithinAt,
    fun x hx => (he x hx).symm⟩
end GlobalTheory.HoloLog
