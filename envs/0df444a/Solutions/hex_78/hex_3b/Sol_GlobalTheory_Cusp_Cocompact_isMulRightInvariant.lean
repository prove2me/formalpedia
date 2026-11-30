-- Prove2me | solution 1 for GlobalTheory.Cusp.Cocompact.isMulRightInvariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:58:18.359124+00:00
-- url     : https://prove2.me/submissions/0bcb7dab-34bc-49c9-9f4b-adcd02ad7146

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_8b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegrableOnFundamentalDomainOfCocompact
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Theorems.hex_be.hex_f7.Thm_GlobalTheory_Cusp_Cocompact_measure_ne_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Cusp
variable {G : Type} [Group G] [TopologicalSpace G] (Γ N : Subgroup G)
variable [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [DiscreteTopology Γ]
  [LocallyCompactSpace N]
variable {Γ N} {φ ψ : G → ℂ} {μ : Measure N} {𝓕 : Set N}
open GlobalTheory.Cusp.Cocompact
variable (hc : Cocompact Γ N)
include hc
namespace GlobalTheory.Cusp.Cocompact
theorem _root_.solution (μ : Measure N) [μ.IsHaarMeasure] : μ.IsMulRightInvariant := ⟨fun g => by
  have h := isFundamentalDomain_stdDom (Γ.subgroupOf N) μ
  have e := Measure.isMulLeftInvariant_eq_smul (μ.map (· * g)) μ
  have h' : IsFundamentalDomain (Γ.subgroupOf N) ((· * g) ⁻¹' stdDom (Γ.subgroupOf N)) μ :=
    h.preimage_of_equiv ⟨measurable_mul_const g, e ▸ Measure.smul_absolutelyContinuous⟩ Function.bijective_id
      fun γ x => mul_assoc _ _ _
  have h1 := h'.measure_eq h
  rw [← Measure.map_apply (measurable_mul_const g) (measurableSet_stdDom _), e, Measure.smul_apply, ENNReal.smul_def,
    smul_eq_mul, ENNReal.mul_eq_right (h.measure_ne_zero (NeZero.ne μ)) (hc.measure_ne_top h), ENNReal.coe_eq_one] at h1
  rw [e, h1, one_smul]⟩
end GlobalTheory.Cusp.Cocompact
