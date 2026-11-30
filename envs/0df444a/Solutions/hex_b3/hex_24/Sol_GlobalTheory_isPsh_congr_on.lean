-- Prove2me | solution 1 for GlobalTheory.isPsh_congr_on
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:17:27.66211+00:00
-- url     : https://prove2.me/submissions/6a2b6b33-a865-4e59-851a-876604960fd6

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_3d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshCongrOn
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open GlobalTheory
open Metric
namespace GlobalTheory
theorem _root_.solution (D : ℕ) (U : Set (Fin D → ℂ)) (φ ψ : (Fin D → ℂ) → ℝ)
    (hφ : ReciprocityTheory.AnForm.A.IsPsh U φ) (h : ∀ z ∈ U, φ z = ψ z) :
    ReciprocityTheory.AnForm.A.IsPsh U ψ := by
  obtain ⟨husc, hmean⟩ := hφ
  refine ⟨fun x hx => UpperSemicontinuousWithinAt.congr_of_eventuallyEq (f := φ) (g := ψ)
    (husc x hx) hx (eventually_nhdsWithin_of_forall h), fun z w hdisc => ?_⟩
  obtain ⟨hint, hle⟩ := hmean z w hdisc
  have heq : Set.EqOn (fun ζ : ℂ => φ (z + ζ • w)) (fun ζ : ℂ => ψ (z + ζ • w))
      (sphere (0 : ℂ) |(1 : ℝ)|) := by
    intro ζ hζ
    have hn : ‖ζ‖ = 1 := by simpa using hζ
    exact h _ (hdisc ζ hn.le)
  have hz : z ∈ U := by simpa using hdisc 0 (by simp)
  refine ⟨(circleIntegrable_congr heq).1 hint, ?_⟩
  rw [← h z hz, ← Real.circleAverage_congr_sphere heq]
  exact hle
end GlobalTheory
