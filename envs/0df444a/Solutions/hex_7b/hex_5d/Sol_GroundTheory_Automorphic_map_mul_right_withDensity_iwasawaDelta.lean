-- Prove2me | solution 1 for GroundTheory.Automorphic.map_mul_right_withDensity_iwasawaDelta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:19:05.713928+00:00
-- url     : https://prove2.me/submissions/e4556e8f-c668-45bf-93e0-7e54ff3d19f2

import Mathlib
import Definitions.hex_af.hex_21.Def_GroundTheory_AutomorphicForms_RealIwasawaUnipotentHaar
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Theorems.hex_0f.hex_83.Thm_GroundTheory_Automorphic_measurable_iwasawaDelta_diagPos
import Theorems.hex_46.hex_41.Thm_GroundTheory_Automorphic_iwasawaDelta_diagPos_mul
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
variable [MeasurableSpace (GL n 𝕜)] [BorelSpace (GL n 𝕜)]
namespace GroundTheory.Automorphic
theorem _root_.solution (μ : Measure (diagPosSubgroup n 𝕜))
    [μ.IsHaarMeasure] (a' : diagPosSubgroup n 𝕜) :
    map (· * a') (μ.withDensity fun a => (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞)) =
      (iwasawaDelta ((a'⁻¹ : diagPosSubgroup n 𝕜) : GL n 𝕜) : ℝ≥0∞) •
        μ.withDensity fun a => (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞) := by
  ext s hs
  rw [map_apply (measurable_mul_const a') hs, withDensity_apply _ (measurable_mul_const a' hs),
    Measure.smul_apply, withDensity_apply _ hs, smul_eq_mul,
    ← lintegral_indicator (measurable_mul_const a' hs), ← lintegral_indicator hs]
  have e : ∀ a : diagPosSubgroup n 𝕜,
      ((· * a') ⁻¹' s).indicator (fun a => (iwasawaDelta (a : GL n 𝕜) : ℝ≥0∞)) a =
        s.indicator (fun x => (iwasawaDelta ((x * a'⁻¹ : diagPosSubgroup n 𝕜) : GL n 𝕜) : ℝ≥0∞))
          (a * a') := by
    intro a
    by_cases h : a * a' ∈ s
    · rw [indicator_of_mem (show a ∈ (· * a') ⁻¹' s from h), indicator_of_mem h, mul_inv_cancel_right]
    · rw [indicator_of_notMem (show a ∉ (· * a') ⁻¹' s from h), indicator_of_notMem h]
  simp_rw [e]
  rw [lintegral_mul_right_eq_self (fun x => s.indicator (fun x =>
    (iwasawaDelta ((x * a'⁻¹ : diagPosSubgroup n 𝕜) : GL n 𝕜) : ℝ≥0∞)) x) a']
  rw [← lintegral_const_mul _ ((measurable_iwasawaDelta_diagPos).indicator hs)]
  congr 1
  funext x
  by_cases hx : x ∈ s
  · simp only [indicator_of_mem hx, iwasawaDelta_diagPos_mul, ENNReal.coe_mul]
    ring
  · simp [indicator_of_notMem hx]
end GroundTheory.Automorphic
