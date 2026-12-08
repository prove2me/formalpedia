-- Prove2me | solution 1 for GlobalTheory.CovolIndep.lintegral_mul_eq_of_measurable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T17:08:14.166903+00:00
-- url     : https://prove2.me/submissions/41f908d2-94df-4d47-9d8e-79ac39f8e8c5

import Mathlib
import Definitions.hex_fd.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnimodularAndLintegralUnfoldOfLattice
import Definitions.hex_ea.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AeMeasureSetOfSmulMemEqZero
import Definitions.hex_95.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMulMeasureInterSmulPreimageOfInvariantStatement
import Definitions.hex_5e.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalDomainUnfoldRefoldMeasureStatement
import Definitions.hex_b1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AeMeasureSmulPreimageFundamentalDomainEqStatement
import Definitions.hex_d0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqOfSetLIntegralEq
import Theorems.hex_04.hex_2d.Thm_GlobalTheory_CovolIndep_measure_mul_setLIntegral_eq
import Theorems.hex_64.hex_d7.Thm_GlobalTheory_CovolIndep_lintegral_unfold_eq
import Theorems.hex_ae.hex_61.Thm_GlobalTheory_CovolIndep_ae_measure_setOf_smul_mem_eq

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
theorem _root_.solution [MeasurableMul₂ S] [MeasurableInv S] (ν : Measure S)
    [SFinite ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant] (μ : Measure X) [SFinite μ]
    [SMulInvariantMeasure S X μ] (Γ₁ Γ₂ : Subgroup S) [Countable Γ₁] [Countable Γ₂]
    (D₁ D₂ : Set X) (E₁ E₂ : Set S) (hD₁m : MeasurableSet D₁) (hD₂m : MeasurableSet D₂)
    (hE₂m : MeasurableSet E₂)
    (hD₁ : IsFundamentalDomain Γ₁ D₁ μ) (hD₂ : IsFundamentalDomain Γ₂ D₂ μ)
    (hE₁ : IsFundamentalDomain Γ₁ E₁ ν) (hE₂ : IsFundamentalDomain Γ₂ E₂ ν)
    (ψ : X → ℝ≥0∞) (hψ : Measurable ψ) (hinv : ∀ (s : S) (x : X), ψ (s • x) = ψ x) :
    ν E₂ * ∫⁻ x in D₁, ψ x ∂μ = ν E₁ * ∫⁻ x in D₂, ψ x ∂μ := by
  rw [measure_mul_setLIntegral_eq ν μ D₁ hD₁m E₂ hE₂m ψ hψ hinv,
    lintegral_unfold_eq ν μ Γ₂ D₁ D₂ hD₁m hD₂ E₂ hE₂m hE₂ ψ hψ hinv, ← lintegral_const_mul _ hψ]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [ae_measure_setOf_smul_mem_eq ν μ Γ₁ D₁ hD₁m hD₁ E₁ hE₁] with y hy
  have : ν {s : S | s⁻¹ • y ∈ D₁} = ν {s : S | s • y ∈ D₁} := by
    change ν ({s : S | s • y ∈ D₁}⁻¹) = _
    exact Measure.measure_inv (μ := ν) _
  rw [this, hy, mul_comm]
end GlobalTheory.CovolIndep
