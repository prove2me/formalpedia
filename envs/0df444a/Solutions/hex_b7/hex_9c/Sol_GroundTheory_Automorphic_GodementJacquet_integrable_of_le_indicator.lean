-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.integrable_of_le_indicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:55:14.314429+00:00
-- url     : https://prove2.me/submissions/be3a35da-3ce8-465f-95a9-eaaa7cdf33b8

import Mathlib
import Definitions.hex_80.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZetaConv
import Definitions.hex_54.hex_e0.Def_GroundTheory_AutomorphicForms_GL2_GJLeviZeta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic MeasureTheory Polynomial ValuativeRel
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
  [MeasurableSpace (levi F n β)] [BorelSpace (levi F n β)]
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution {μ : Measure (levi F n β)} {G H : levi F n β → ℂ}
    (hG : Continuous G) {C : ℝ} (hC : 0 ≤ C) {E : Set (levi F n β)}
    (hH : ∫⁻ m, E.indicator (fun m => ‖H m‖ₑ) m ∂μ < ⊤)
    (hle : ∀ m, ‖G m‖ ≤ C * E.indicator (fun m => ‖H m‖) m) : Integrable G μ := by
  refine ⟨hG.aestronglyMeasurable, ?_⟩
  have hpt : ∀ m, ‖G m‖ₑ ≤ ENNReal.ofReal C * E.indicator (fun m => ‖H m‖ₑ) m := by
    intro m
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (hle m)).trans_eq ?_
    rw [ENNReal.ofReal_mul hC]
    congr 1
    by_cases hm : m ∈ E
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, ofReal_norm]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, ENNReal.ofReal_zero]
  calc ∫⁻ m, ‖G m‖ₑ ∂μ ≤ ∫⁻ m, ENNReal.ofReal C * E.indicator (fun m => ‖H m‖ₑ) m ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal C * ∫⁻ m, E.indicator (fun m => ‖H m‖ₑ) m ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hH
end GroundTheory.Automorphic.GodementJacquet
