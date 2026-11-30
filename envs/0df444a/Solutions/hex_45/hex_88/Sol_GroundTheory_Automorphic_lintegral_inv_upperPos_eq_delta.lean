-- Prove2me | solution 1 for GroundTheory.Automorphic.lintegral_inv_upperPos_eq_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:38:17.239375+00:00
-- url     : https://prove2.me/submissions/b23066df-df58-4fcf-aa9e-cb38cd4bf7c7

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Theorems.hex_0f.hex_83.Thm_GroundTheory_Automorphic_measurable_iwasawaDelta_diagPos
import Theorems.hex_f6.hex_d8.Thm_GroundTheory_Automorphic_lintegral_upperPos_eq
import Theorems.hex_01.hex_4a.Thm_GroundTheory_Automorphic_lintegral_inv_upperPos_eq
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_23.hex_2d.Thm_GroundTheory_Automorphic_iwasawaDelta_diagUnipotentMul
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
theorem _root_.solution (μB : Measure (upperPosSubgroup n 𝕜))
    [μB.IsHaarMeasure] :
    ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : upperPosSubgroup n 𝕜 → ℝ≥0∞, Measurable f →
      ∫⁻ b, f b ∂μB.inv = c * ∫⁻ b, (iwasawaDelta (b : GL n 𝕜) : ℝ≥0∞) * f b ∂μB := by
  let μA : Measure (diagPosSubgroup n 𝕜) := Measure.haar
  let μN : Measure (upperUnipotentSubgroup n 𝕜) := Measure.haar
  obtain ⟨c1, hc1, h1⟩ := lintegral_upperPos_eq μA μN μB
  obtain ⟨c2, hc2, h2⟩ := lintegral_inv_upperPos_eq μA μN μB
  refine ⟨c2 * c1⁻¹, mul_ne_zero hc2 (inv_ne_zero hc1), fun f hf => ?_⟩
  have hδB : Measurable fun b : upperPosSubgroup n 𝕜 => (iwasawaDelta (b : GL n 𝕜) : ℝ≥0∞) := by
    have e : (fun b : upperPosSubgroup n 𝕜 => (iwasawaDelta (b : GL n 𝕜) : ℝ≥0∞)) =
        (fun a : diagPosSubgroup n 𝕜 => (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞)) ∘ upperPosDiagPart := by
      funext b
      simp only [Function.comp_apply]
      conv_lhs => rw [← diagUnipotentMul_parts b]
      rw [iwasawaDelta_diagUnipotentMul]
    rw [e]
    exact measurable_iwasawaDelta_diagPos.comp continuous_upperPosDiagPart.measurable
  rw [h2 f hf, h1 (fun b => (iwasawaDelta (b : GL n 𝕜) : ℝ≥0∞) * f b) (hδB.mul hf)]
  simp_rw [iwasawaDelta_diagUnipotentMul]
  have hinner : ∀ a : diagPosSubgroup n 𝕜,
      ∫⁻ u, (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞) * f (diagUnipotentMul (a, u)) ∂μN =
        (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞) * ∫⁻ u, f (diagUnipotentMul (a, u)) ∂μN :=
    fun a => lintegral_const_mul' _ _ ENNReal.coe_ne_top
  simp_rw [hinner]
  rw [ENNReal.coe_mul, mul_assoc, ← mul_assoc ((c1⁻¹ : ℝ≥0) : ℝ≥0∞), ← ENNReal.coe_mul,
    inv_mul_cancel₀ hc1, ENNReal.coe_one, one_mul]
end GroundTheory.Automorphic
