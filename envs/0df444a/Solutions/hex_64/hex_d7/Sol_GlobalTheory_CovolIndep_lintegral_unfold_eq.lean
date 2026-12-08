-- Prove2me | solution 1 for GlobalTheory.CovolIndep.lintegral_unfold_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T06:40:27.763739+00:00
-- url     : https://prove2.me/submissions/c0b86fd8-902b-402b-ae6a-96bedde04680

import Mathlib
import Definitions.hex_fd.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularAndLintegralUnfoldOfLattice
import Definitions.hex_ea.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AeMeasureSetOfSmulMemEqZero
import Definitions.hex_95.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMulMeasureInterSmulPreimageOfInvariantStatement
import Definitions.hex_5e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalDomainUnfoldRefoldMeasureStatement
import Definitions.hex_b1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AeMeasureSmulPreimageFundamentalDomainEqStatement
import Definitions.hex_d0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqOfSetLIntegralEq
import Theorems.hex_5c.hex_c6.Thm_GlobalTheory_T_lintegral_fundamentalDomain_unfold_refold_measure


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
open GlobalTheory GlobalTheory.CovolIndep
variable {S X : Type} [Group S] [MeasurableSpace S] [MeasurableSpace X] [MulAction S X]
  [MeasurableSMul₂ S X]
namespace GlobalTheory.CovolIndep
theorem _root_.solution [MeasurableMul₂ S] [MeasurableInv S] (ν : Measure S) [SFinite ν]
    [ν.IsMulLeftInvariant] (μ : Measure X) [SFinite μ] [SMulInvariantMeasure S X μ]
    (Γ : Subgroup S) [Countable Γ] (D₁ D₂ : Set X) (hD₁ : MeasurableSet D₁)
    (hD₂ : IsFundamentalDomain Γ D₂ μ) (E : Set S) (hE : MeasurableSet E)
    (hEf : IsFundamentalDomain Γ E ν) (ψ : X → ℝ≥0∞) (hψ : Measurable ψ)
    (hinv : ∀ (s : S) (x : X), ψ (s • x) = ψ x) :
    ∫⁻ y, ψ y * ν (E ∩ {s | s⁻¹ • y ∈ D₁}) ∂μ = ∫⁻ y in D₂, ψ y * ν {s | s⁻¹ • y ∈ D₁} ∂μ :=
  GlobalTheory.T.lintegral_fundamentalDomain_unfold_refold_measure S X ν μ Γ D₁ D₂ hD₁ hD₂ E hE hEf ψ hψ hinv
end GlobalTheory.CovolIndep
