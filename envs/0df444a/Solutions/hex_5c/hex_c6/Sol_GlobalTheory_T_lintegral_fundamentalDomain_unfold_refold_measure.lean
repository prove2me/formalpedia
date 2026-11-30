-- Prove2me | solution 1 for GlobalTheory.T.lintegral_fundamentalDomain_unfold_refold_measure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:37:40.569675+00:00
-- url     : https://prove2.me/submissions/3995dafe-0027-4267-bb87-9bfda545d0c3

import Mathlib
import Definitions.hex_3c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalDomainUnfoldRefoldMeasure
import Mathlib
import Definitions.hex_ea.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AeMeasureSetOfSmulMemEqZero
import Definitions.hex_5e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalDomainUnfoldRefoldMeasureStatement
import Theorems.hex_25.hex_79.Thm_GlobalTheory_CovolIndep_lintegral_unfold_refold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (S X : Type) [Group S] [MeasurableSpace S] [MeasurableSpace X] [MulAction S X] [MeasurableSMul₂ S X] [MeasurableMul₂ S] [MeasurableInv S] (ν : Measure S) [SFinite ν] [ν.IsMulLeftInvariant] (μ : Measure X) [SFinite μ] [SMulInvariantMeasure S X μ] (Γ : Subgroup S) [Countable Γ] (D₁ D₂ : Set X), MeasurableSet D₁ → IsFundamentalDomain Γ D₂ μ → ∀ (E : Set S), MeasurableSet E → IsFundamentalDomain Γ E ν → ∀ (ψ : X → ℝ≥0∞), Measurable ψ → (∀ (s : S) (x : X), ψ (s • x) = ψ x) → ∫⁻ y, ψ y * ν (E ∩ {s | s⁻¹ • y ∈ D₁}) ∂μ = ∫⁻ y in D₂, ψ y * ν {s | s⁻¹ • y ∈ D₁} ∂μ := by
  first | exact @GlobalTheory.CovolIndep.lintegral_unfold_refold | exact GlobalTheory.CovolIndep.lintegral_unfold_refold | (intros; apply GlobalTheory.CovolIndep.lintegral_unfold_refold <;> assumption)
end _root_.GlobalTheory.T
