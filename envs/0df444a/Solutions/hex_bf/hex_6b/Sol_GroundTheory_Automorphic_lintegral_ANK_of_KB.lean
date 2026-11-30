-- Prove2me | solution 1 for GroundTheory.Automorphic.lintegral_ANK_of_KB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:05:36.333225+00:00
-- url     : https://prove2.me/submissions/8c312b7d-2ec8-4baf-8344-0bb5495f3138

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Theorems.hex_f6.hex_d8.Thm_GroundTheory_Automorphic_lintegral_upperPos_eq
import Theorems.hex_e5.hex_36.Thm_GroundTheory_Automorphic_continuous_unitary_toUnits
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set MeasureTheory Measure
open scoped ComplexOrder NNReal ENNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
variable [WellFoundedLT n] [LocallyFiniteOrderBot n] [MeasurableSpace (GL n 𝕜)]
  [BorelSpace (GL n 𝕜)]
namespace GroundTheory.Automorphic
theorem _root_.solution {μG : Measure (GL n 𝕜)} [μG.IsInvInvariant]
    [MeasurableSpace (unitaryGroup n 𝕜)] [BorelSpace (unitaryGroup n 𝕜)]
    {μK : Measure (unitaryGroup n 𝕜)} [SFinite μK] [μK.IsInvInvariant]
    (μA : Measure (diagPosSubgroup n 𝕜)) [μA.IsHaarMeasure]
    (μN : Measure (upperUnipotentSubgroup n 𝕜)) [μN.IsHaarMeasure]
    (μB : Measure (upperPosSubgroup n 𝕜)) [μB.IsHaarMeasure]
    (hKB : ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : GL n 𝕜 → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂μG = c * ∫⁻ k, ∫⁻ b, f (Unitary.toUnits k * b) ∂μB.inv ∂μK) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : GL n 𝕜 → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂μG = c * ∫⁻ a, ∫⁻ u, ∫⁻ k, f (a * u * Unitary.toUnits k) ∂μK ∂μN ∂μA := by
  obtain ⟨c, hc, h⟩ := hKB
  obtain ⟨c1, hc1, h1⟩ := lintegral_upperPos_eq μA μN μB
  refine ⟨c * c1, mul_ne_zero hc hc1, fun f hf => ?_⟩
  have hmF : Measurable fun p : upperPosSubgroup n 𝕜 × unitaryGroup n 𝕜 =>
      f ((p.1 : GL n 𝕜) * Unitary.toUnits p.2) :=
    hf.comp ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_unitary_toUnits.comp continuous_snd)).measurable
  have hmF' : Measurable fun p : unitaryGroup n 𝕜 × upperPosSubgroup n 𝕜 =>
      f ((p.2 : GL n 𝕜) * (Unitary.toUnits p.1)⁻¹) :=
    hf.comp ((continuous_subtype_val.comp continuous_snd).mul
      (continuous_unitary_toUnits.comp continuous_fst).inv).measurable
  rw [← lintegral_inv_eq_self (μ := μG) f, h (fun g => f g⁻¹) (hf.comp measurable_inv)]
  have step2 : ∀ k : unitaryGroup n 𝕜,
      ∫⁻ b, f ((Unitary.toUnits k * (b : GL n 𝕜))⁻¹) ∂μB.inv =
        ∫⁻ b, f ((b : GL n 𝕜) * (Unitary.toUnits k)⁻¹) ∂μB := by
    intro k
    rw [Measure.inv_def, lintegral_map _ measurable_inv]
    · simp only [Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv]
    · exact hf.comp (measurable_inv.comp ((measurable_const_mul _).comp measurable_subtype_coe))
  rw [lintegral_congr step2, lintegral_lintegral_swap hmF'.aemeasurable]
  have step3 : ∀ b : upperPosSubgroup n 𝕜,
      ∫⁻ k, f ((b : GL n 𝕜) * (Unitary.toUnits k)⁻¹) ∂μK =
        ∫⁻ k, f ((b : GL n 𝕜) * Unitary.toUnits k) ∂μK := by
    intro b
    have := lintegral_inv_eq_self (μ := μK) (fun k => f ((b : GL n 𝕜) * Unitary.toUnits k))
    simpa only [map_inv] using this
  rw [lintegral_congr step3, h1 _ hmF.lintegral_prod_right']
  simp only [coe_diagUnipotentMul]
  rw [ENNReal.coe_mul, mul_assoc]
end GroundTheory.Automorphic
